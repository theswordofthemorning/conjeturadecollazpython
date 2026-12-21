"""Reproducir los núcleos de la elección de la cima y de la visita de precio mínimo."""
from argparse import ArgumentParser
from pathlib import Path
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar


def formal(op):
    destino = op.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    nombres = ['UnSigno', 'FranjaPalabras', 'IntervaloVisita', 'UltimoImpar',
               'PrecioLibre', 'FinDeRacha', 'BandasLibres', 'Diadica',
               'ColaInversa', 'MinimoCima', 'CimaCiclo', 'CentroCima']
    if op.globales:
        nombres.extend(['AvisoPrevio', 'VentanaBandas', 'PrecioNatural',
                        'UltimaAltura', 'PrimerGlobal'])
    for p in [*BASE, *(FASE/'lean'/(n+'.lean') for n in nombres)]:
        print(compilar(p, destino, entorno), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--globales', action='store_true')
    formal(p.parse_args())
