"""Evidencia por el núcleo de Lean, sin native_decide ni bibliotecas externas."""
import argparse
import csv
import os
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import subprocess
import sys

FASE = Path(__file__).resolve().parents[1]
BASE = [
    FASE.parent / 'raton20261212' / 'Salidas.lean',
    FASE.parent / 'zorro20261213' / 'Reinicios.lean',
    FASE / 'lean' / 'VueltaVecina.lean',
    FASE / 'lean' / 'GiroMinimo.lean',
]


def ejecutar(orden, carpeta, entorno):
    proceso = subprocess.run(orden, cwd=carpeta, env=entorno, text=True,
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proceso.returncode or 'sorryAx' in proceso.stdout or 'uses `sorry`' in proceso.stdout:
        raise RuntimeError(f'{orden}\n{proceso.stdout}')
    return proceso.stdout


def compilar(ruta, destino, entorno):
    nombre = ruta.stem
    salida = ejecutar(['lean', '-j1', '-s131072', '-DautoImplicit=false',
                       '-o', str(destino / (nombre + '.olean')), ruta.name],
                      ruta.parent, entorno)
    if 'replaying ' + nombre not in ejecutar(['leanchecker', '-v', nombre], destino, entorno):
        raise RuntimeError(f'Sin reproducción de {nombre}')
    axiomas = [l for l in salida.splitlines() if 'axioms' in l]
    if nombre.startswith('FilasGiro') and (len(axiomas) != 2 or
            'does not depend on any axioms' not in axiomas[0]):
        raise RuntimeError(salida)
    return '\n'.join([nombre + ' OK', *axiomas])


def escribir_grupo(destino, indice, filas):
    nombre = f'FilasGiro{indice:03}'
    ruta = destino / (nombre + '.lean')
    datos = ',\n'.join(f'  ({r},{t},{j},{i})' for r, t, j, i in filas)
    ruta.write_text(f'''import GiroMinimo
namespace {nombre}
open GiroMinimo Salidas
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def datos : List (Nat × Nat × Nat × Nat) := [
{datos}]
theorem calculo : datos.all completa = true := by decide +kernel
theorem filas {{r t j i : Nat}} (h : (r,t,j,i) ∈ datos) :
    389 < i ∧ i≤j ∧ j ≤ 688 ∧
    (∀ q, viva r (i-17) (t+2^(i-16)*q) = true ∧
      viva r (i-16) (t+2^(i-16)*q) = false) ∧
    (∀ l<j, base r t ≤ iterar l (base r t)) ∧
    ∀ q, iterar j (base r (t+2^(j-16)*q)) < base r (t+2^(j-16)*q) :=
  garantia (List.all_eq_true.mp calculo _ h)
#print axioms calculo
#print axioms filas
end {nombre}
''', encoding='utf-8')
    return ruta


def verificar(args):
    destino = args.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip())
    for fuente in BASE:
        print(compilar(fuente, destino, entorno), flush=True)
    with args.tabla.open(encoding='utf-8') as archivo:
        datos = [tuple(int(f[c]) for c in ('padre', 't', 'primer_descenso', 'rechazo'))
                 for f in csv.DictReader(archivo)]
    padres = [int(l.split()[0]) for l in args.padres.read_text(encoding='utf-8').splitlines()]
    if len(set(padres)) != 6800 or [d[0] for d in datos] != padres:
        raise ValueError('Faltan padres o el orden difiere')
    if min(t for _, t, _, _ in datos) < 0:
        raise ValueError('Parámetro negativo')
    if (287983, 22345527, 688, 688) not in datos:
        raise ValueError('Falta el caso extremo')
    tamano = 50
    fuentes = [escribir_grupo(destino, k // tamano, datos[k:k + tamano])
               for k in range(0, len(datos), tamano)]
    with ThreadPoolExecutor(max_workers=args.trabajos) as cola:
        for verificado in cola.map(lambda f: compilar(f, destino, entorno), fuentes):
            print(verificado, flush=True)
            print(verificado.splitlines()[0], file=sys.stderr)
    print(f'{len(fuentes)} grupos, {len(datos)} filas')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--trabajos', type=int, required=True)
    p.add_argument('--tabla', type=Path, required=True)
    p.add_argument('--padres', type=Path, required=True)
    verificar(p.parse_args())
