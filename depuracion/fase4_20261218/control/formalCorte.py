"""Control de las traslaciones, la banda y los tres destinos."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar


def formal(destino):
    destino = destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    nombres = ['UnSigno', 'FranjaPalabras', 'IntervaloVisita', 'BandaSemilla']
    for p in [*BASE, *(FASE/'lean'/(n+'.lean') for n in nombres)]:
        print(compilar(p, destino, entorno), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    formal(p.parse_args().destino)
