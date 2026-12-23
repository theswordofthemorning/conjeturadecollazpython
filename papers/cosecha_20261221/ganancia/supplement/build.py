"""Rebuild and replay the Lean declarations using only the pinned Lean toolchain."""
import hashlib
import os
import sys
import re
import subprocess
import tempfile
from pathlib import Path

BASE = Path(__file__).resolve().parent
FUENTES = BASE / 'lean'
ADMITIDOS = {'propext', 'Classical.choice', 'Quot.sound'}


def orden():
    modulos = {p.stem: p for p in FUENTES.glob('*.lean')}
    listos = set()
    while len(listos) < len(modulos):
        antes = len(listos)
        for nombre in sorted(modulos):
            if nombre in listos:
                continue
            archivo = modulos[nombre]
            texto = archivo.read_text(encoding='utf-8')
            if re.search(r'\b(sorry|sorryAx|admit|native_decide|axiom|unsafe)\b', texto):
                raise ValueError(nombre)
            deps = re.findall(r'^import\s+(\S+)', texto, re.M)
            if any(dep not in listos and not dep.startswith('Mathlib.') for dep in deps):
                continue
            yield archivo
            listos.add(nombre)
        if len(listos) == antes:
            raise RuntimeError(sorted(set(modulos) - listos))


def ejecutar(orden, entorno):
    p = subprocess.run(orden, cwd=FUENTES, env=entorno, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or 'sorryAx' in p.stdout or 'uses ' + chr(96) + 'sorry' in p.stdout:
        raise RuntimeError(f'{orden[0]} failed\n{p.stdout}')
    return p.stdout.strip()


def verificar(destino):
    entorno = os.environ.copy()
    previo = entorno.get('LEAN_PATH', '')
    entorno['LEAN_PATH'] = str(destino) + (os.pathsep + previo if previo else '')
    print(ejecutar(['lean', '--version'], entorno), flush=True)
    modulos = consultas = 0
    for fuente in orden():
        nombre = fuente.stem
        huella = hashlib.sha256(fuente.read_bytes()).hexdigest()
        print(nombre, huella, flush=True)
        objeto = destino / (nombre + '.olean')
        datos = ejecutar(['lean', '-j2', '-s131072', '-DautoImplicit=false',
                          '-o', str(objeto), fuente.name], entorno)
        declaradas = re.findall(r'^#print axioms\s+(\S+)', fuente.read_text(encoding='utf-8'), re.M)
        leidas = []
        for linea in datos.splitlines():
            m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*)\]|does not depend on any axioms)", linea)
            if not m:
                if 'warning:' in linea:
                    print(linea, file=sys.stderr)
                continue
            axiomas = set(m[2].split(', ')) if m[2] else set()
            if not axiomas <= ADMITIDOS:
                raise RuntimeError(linea)
            leidas.append(m[1])
            print(linea)
        if declaradas != leidas:
            raise RuntimeError(f'{nombre} has incomplete axiom checks\n{datos}')
        salida = ejecutar(['leanchecker', '-v', nombre], entorno)
        if 'replaying ' + nombre not in salida:
            raise RuntimeError(salida)
        modulos += 1
        consultas += len(leidas)
        print('replayed', nombre, flush=True)
    print('modules', modulos, 'axiom queries', consultas)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as carpeta:
        verificar(Path(carpeta))
