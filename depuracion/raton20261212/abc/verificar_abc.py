"""Comprobación aislada de abc y del teorema 2.1 de Rozier en Lean 4.34.1."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import graphlib
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import time


VERSION = '0a7d702ba75db81ba09de7600adeefcd637588c1'
MATHLIB = 'd13f23b723b8a846827a245b89c10fc7d3f11612'
LEAN = 'leanprover/lean4:v4.34.1'
PRINCIPAL = 'OAI.NumberTheory.ABC.Main'
LISTA = '901d8557a0b2a537f47f016403a11af1216acf13bcb82021a7ba3806b65b4d49'
AQUI = Path(__file__).resolve().parent


def orden(*args, carpeta=None, leer=False):
    return subprocess.run(args, cwd=carpeta, check=True, text=True,
                          stdout=subprocess.PIPE if leer else None).stdout


def clonar(carpeta, url, revision, indice=False):
    if not carpeta.exists():
        orden('git', 'init', '-q', carpeta)
        orden('git', 'remote', 'add', 'origin', url, carpeta=carpeta)
        filtro = ['--filter=blob:none'] if indice else []
        orden('git', 'fetch', '-q', '--depth=1', *filtro, 'origin', revision, carpeta=carpeta)
        if indice:
            orden('git', 'update-ref', 'HEAD', revision, carpeta=carpeta)
        else:
            orden('git', 'checkout', '-q', '--detach', revision, carpeta=carpeta)
    if orden('git', 'rev-parse', 'HEAD', carpeta=carpeta, leer=True).strip() != revision:
        raise ValueError(f'Revisión inesperada en {carpeta}')
    if not indice:
        orden('git', 'diff', '--quiet', 'HEAD', '--', carpeta=carpeta)


def archivo(modulo):
    if not re.fullmatch(r'OAI(\.\w+)+', modulo):
        raise ValueError(modulo)
    return Path('lean', modulo.replace('.', '/')+'.lean')


def fuentes(descargar):
    arbol = orden('git', 'ls-tree', '-r', 'HEAD', 'lean/OAI', carpeta='indice', leer=True)
    hashes = {fila.split('\t')[1]: fila.split()[2] for fila in arbol.splitlines()}

    def comprobar(modulo):
        ruta = archivo(modulo)
        esperado = hashes[str(ruta)]
        if descargar and not ruta.exists():
            ruta.parent.mkdir(parents=True, exist_ok=True)
            url = f'https://raw.githubusercontent.com/openai/math/{VERSION}/{ruta}'
            orden('curl', '-fsSL', '--retry', '3', '--max-time', '45', url, '-o', ruta)
        datos = ruta.read_bytes()
        if hashlib.sha1(f'blob {len(datos)}\0'.encode()+datos).hexdigest() != esperado:
            raise ValueError(f'El contenido no coincide con Git en {ruta}')
        texto = re.sub(r'/-.*?-/|--[^\n]*', '', datos.decode(), flags=re.S)
        return re.findall(r'^\s*(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?([\w.]+)',
                          texto, re.M)

    modulos = {}
    pendientes = [PRINCIPAL]
    with ThreadPoolExecutor(5) as grupo:
        while pendientes:
            modulos.update(zip(pendientes, grupo.map(comprobar, pendientes)))
            pendientes = sorted({m for deps in modulos.values() for m in deps
                                 if m.startswith('OAI.') and m not in modulos})
    firma = hashlib.sha256(('\n'.join(sorted(modulos))+'\n').encode()).hexdigest()
    if firma != LISTA:
        raise ValueError('Cambió la lista de fuentes')
    print(f'{len(modulos)} módulos contrastados con Git {VERSION}', flush=True)
    return modulos


def preparar(modulos):
    orden('elan', 'toolchain', 'install', LEAN)
    biblioteca = Path('mathlib')
    clonar(biblioteca, 'https://github.com/leanprover-community/mathlib4.git', MATHLIB)
    for paquete in json.loads((biblioteca/'lake-manifest.json').read_text())['packages']:
        clonar(biblioteca/'.lake/packages'/paquete['name'], paquete['url'], paquete['rev'])
    externos = sorted({m for deps in modulos.values() for m in deps if m.startswith('Mathlib')})
    orden('lake', 'exe', 'cache', 'get', *externos, carpeta=biblioteca)


def compilar(nombre, local=False):
    ruta = Path(nombre.replace('.', '/')+'.lean')
    objeto = Path('resultado', ruta.with_suffix('.olean')).resolve()
    objeto.parent.mkdir(parents=True, exist_ok=True)
    opciones = [] if local else ['-DautoImplicit=false']
    with open(Path('resultado', nombre+'.log'), 'w') as registro:
        resultado = subprocess.run(['lean', '-j1', *opciones, '-o', objeto, ruta],
                                   cwd='lean', stdout=registro, stderr=subprocess.STDOUT)
    informe = Path('resultado', nombre+'.log').read_text()
    if resultado.returncode or 'sorryAx' in informe or "uses 'sorry'" in informe:
        raise RuntimeError(nombre+'\n'+informe)
    if local and nombre == 'RozierVerificado':
        print(informe)
        if 'UnParRozier.un_par' not in informe or informe.count('depends on axioms') != 3:
            raise ValueError('Faltan declaraciones o axiomas')
        for lista in re.findall(r'depends on axioms: \[([^\]]*)\]', informe):
            if set(lista.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise ValueError(lista)


def construir(modulos, procesos):
    grafo = graphlib.TopologicalSorter({m: [x for x in deps if x in modulos]
                                        for m, deps in modulos.items()})
    grafo.prepare()
    hechos = 0
    with ThreadPoolExecutor(procesos) as grupo:
        while grafo.is_active():
            capa = grafo.get_ready()
            list(grupo.map(compilar, capa))
            grafo.done(*capa)
            hechos += len(capa)
            print(f'{hechos}/{len(modulos)}', flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--trabajo', type=Path, required=True)
    p.add_argument('--procesos', type=int, required=True)
    p.add_argument('--modo', choices=['completo', 'local', 'enlace'], required=True)
    p.add_argument('--repetir', action='store_true')
    args = p.parse_args()
    if args.procesos < 1:
        p.error('Se necesita al menos un proceso')
    inicio = time.monotonic()
    base = args.trabajo.resolve()
    base.mkdir(parents=True, exist_ok=True)
    if args.modo == 'completo' and any(base.iterdir()):
        p.error('Para una instalación limpia se requiere una carpeta de trabajo vacía')
    os.chdir(base)
    for clave, ruta in [('ELAN_HOME', 'elan'), ('MATHLIB_CACHE_DIR', 'cache'),
                        ('XDG_CACHE_HOME', 'cache_local')]:
        os.environ[clave] = str(base/ruta)
    os.environ['LEAN_NUM_THREADS'] = str(args.procesos)
    os.environ['ELAN_TOOLCHAIN'] = LEAN
    os.environ.pop('LEAN_PATH', None)
    if args.modo == 'completo':
        clonar(Path('indice'), 'https://github.com/openai/math.git', VERSION, indice=True)
    if orden('git', 'rev-parse', 'HEAD', carpeta='indice', leer=True).strip() != VERSION:
        raise ValueError('Índice de otra revisión')
    modulos = fuentes(args.modo == 'completo')
    if args.modo == 'completo':
        preparar(modulos)
    if orden('git', 'rev-parse', 'HEAD', carpeta='mathlib', leer=True).strip() != MATHLIB:
        raise ValueError('Otra versión de Mathlib')
    version = orden('lean', '--version', leer=True)
    print(version.strip(), flush=True)
    if 'version 4.34.1,' not in version:
        raise ValueError(version)
    ruta = orden('lake', 'env', 'printenv', 'LEAN_PATH', carpeta='mathlib', leer=True).strip()
    os.environ['LEAN_PATH'] = str(base/'resultado')+os.pathsep+ruta
    if args.modo != 'enlace':
        construir(modulos, args.procesos)
    for nombre in ['Salidas', 'PuenteFases', 'Copa', 'TresUnos', 'UnParRozier',
                   'RozierDesdeABC', 'RozierVerificado']:
        origen = AQUI if nombre.startswith('Rozier') else AQUI.parent
        shutil.copyfile(origen/(nombre+'.lean'), Path('lean', nombre+'.lean'))
        compilar(nombre, local=True)
    if args.repetir:
        os.environ['LEAN_NUM_THREADS'] = '1'
        orden('leanchecker', '-v', PRINCIPAL, 'OAI.NumberTheory.ABC.FiniteObstruction',
              'OAI.NumberTheory.ABC.Rational.Reduction', 'RozierDesdeABC', 'RozierVerificado',
              carpeta='lean')
    print(f'Tiempo total {time.monotonic()-inicio:.1f} s')


if __name__ == '__main__':
    main()
