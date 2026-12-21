"""Comprobar la reducción general y reconstruir cotas numéricas en el núcleo."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar
from franjaB import leer


def pieza(destino, h, b, datos):
    filas = [(i, c, k, d) for H, B, i, k, d, a, c in datos if H == h and B == b]
    assert filas and filas[-1][0] == h and len({i for i, *_ in filas}) == len(filas)
    ramas = '\n'.join(f'  | {i} => ({c},{k},{d})' for i, c, k, d in filas if k)
    nombre = f'CortesFranja{h}B{b}'
    ruta = destino/(nombre+'.lean')
    ruta.write_text(f'''import FranjaTramo
namespace {nombre}
open FranjaTramo
set_option maxHeartbeats 0
set_option maxRecDepth 100000
def tabla : Nat → Nat × Nat × Nat
{ramas}
  | i => (2^i-1,0,0)

theorem calculo : ∀ i < {h+1}, acepta {h} {b} tabla i = true := by decide +kernel
theorem garantia (r : FranjaVisitas.Red {h}) (u : FranjaVisitas.cortes r ≤ {b}) :
    r.sitios.length ≤ {filas[-1][1]} := aplicar r (controles tabla calculo) u
#print axioms calculo
#print axioms garantia
end {nombre}
''', encoding='utf-8')
    return ruta


def verificar(args):
    carpeta = args.destino.resolve()
    carpeta.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(carpeta))
    print(ejecutar(['lean', '--version'], carpeta, entorno).strip(), flush=True)
    modulos = ['FranjaPalabras', 'FranjaVisitas', 'FranjaTramo']
    for archivo in [*BASE, *(FASE/'lean'/(n+'.lean') for n in modulos)]:
        print(compilar(archivo, carpeta, entorno), flush=True)
    datos = list(leer(args.testigos))
    for h in args.techos:
        for b in (0, 1):
            p = pieza(carpeta, h, b, datos)
            salida = compilar(p, carpeta, entorno)
            if 'does not depend on any axioms' not in salida:
                raise ValueError(salida)
            print(salida, flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--techos', type=int, nargs='+', required=True)
    p.add_argument('--testigos', type=Path, required=True)
    p.add_argument('--destino', type=Path, required=True)
    verificar(p.parse_args())
