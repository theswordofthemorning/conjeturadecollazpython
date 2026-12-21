"""Revisar la cuenta de dos signos, la familia de 37 y el descuento."""
from argparse import ArgumentParser
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar


def comprobar(destino):
    destino.mkdir()
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    archivos = ['UnSigno', 'CondensarSigno', 'DosCuentas', 'EscalonInterior']
    for p in [*BASE[:2], *(FASE/'lean'/(n+'.lean') for n in archivos)]:
        print(compilar(p, destino, entorno), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    comprobar(p.parse_args().destino.resolve())
