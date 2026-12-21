"""Verifica los módulos de la comparación tras formalCimas.py --globales."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import FASE, compilar, ejecutar


def formal(op):
    destino = op.destino.resolve(strict=True)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    for nombre in ('UltimosAltos', 'MargenNatural', 'BrechaDoble', 'RelojPrecio', 'BordePrecio'):
        print(compilar(FASE/'lean'/(nombre+'.lean'), destino, entorno), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    formal(p.parse_args())
