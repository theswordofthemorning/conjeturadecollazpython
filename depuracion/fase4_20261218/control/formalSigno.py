"""Comprobar la elección de destino, los precios y las transiciones de aviso."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar


def verificar_signo(destino):
    destino = destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip())
    propios = ['UnSigno', 'PrecioSigno', 'CondensarSigno', 'ReservaSigno']
    for fuente in [*BASE, *(FASE/'lean'/(n+'.lean') for n in propios)]:
        print(compilar(fuente, destino, entorno), flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--destino', type=Path, required=True)
    verificar_signo(parser.parse_args().destino)
