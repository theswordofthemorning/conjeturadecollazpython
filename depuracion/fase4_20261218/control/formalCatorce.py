"""Comprobar las cotas de precisión y ancho usando sólo copias locales de B."""
from argparse import ArgumentParser
from pathlib import Path
import os
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar


def formal(op):
    destino = op.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    nombres = ['UnSigno', 'ReservaSigno', 'PrecioSigno']
    for p in [*BASE, *(FASE/'lean'/(n+'.lean') for n in nombres)]:
        print(compilar(p, destino, entorno), flush=True)
    ajenas = ['CodexBPrecision/CodexBPrecision', 'CodexBLargas/CodexBAncho',
              'CodexBPrecision/CodexB176379', 'CodexBInicial/CodexBAvisos']
    for n in ajenas:
        p = op.fuentes/(n+'.lean')
        copia = destino/p.name
        shutil.copyfile(p, copia)
        print(compilar(copia, destino, entorno), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--fuentes', type=Path, required=True)
    formal(p.parse_args())
