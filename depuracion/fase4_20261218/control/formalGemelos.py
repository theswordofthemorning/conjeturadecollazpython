"""Comprobar el primer cambio de estado y los tritos de sus dos posiciones."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar


def formal(destino):
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, ELAN_TOOLCHAIN='leanprover/lean4:v4.35.0-rc2',
                   LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    for f in [*BASE[:2], FASE/'lean/PrimerCorte.lean', FASE/'lean/TritosCorte.lean']:
        print(compilar(f, destino, entorno), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    formal(p.parse_args().destino.resolve())
