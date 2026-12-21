"""Reproducir el cambio de coordenada y el piloto de Codex B en copia temporal."""
from argparse import ArgumentParser
import os
from pathlib import Path
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar


def verificar(op):
    destino = op.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    nombres = ['UnSigno', 'FranjaPalabras', 'IntervaloVisita', 'BandaSemilla',
               'UltimoImpar', 'PrecioLibre', 'FinDeRacha', 'BandasLibres',
               'MinimoAbierto', 'Diadica', 'VentanaBandas', 'PrecioNatural',
               'PlazoSigno', 'CasasTritos']
    for ruta in [*BASE, *(FASE/'lean'/(k+'.lean') for k in nombres)]:
        print(compilar(ruta, destino, entorno), flush=True)
    for k in ('CodexBTransporte', 'CodexBSeparacion'):
        p = destino/(k+'.lean')
        shutil.copyfile(op.piloto/p.name, p)
        print(compilar(p, destino, entorno), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for k in ('destino', 'piloto'):
        p.add_argument('--'+k, type=Path, required=True)
    verificar(p.parse_args())
