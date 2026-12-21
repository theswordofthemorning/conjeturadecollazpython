"""Axiomas y reproducción de los lemas de los cortes de B y de Astra."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import os
import shutil
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar


def formal(destino,referencia):
    destino = destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(),flush=True)
    locales = ['UnSigno','FranjaPalabras','IntervaloVisita','UltimoImpar',
               'PrecioLibre','FinDeRacha','BandasLibres']
    fuentes = [*BASE,*(FASE/'lean'/(m+'.lean') for m in locales)]
    for m in ['CodexBMinimo','CodexBEnergia']:
        # Sólo se leen las fuentes originales. No se escribe en codexB.
        f = destino/(m+'.lean')
        shutil.copyfile(referencia/f.name,f)
        print(f.name,sha256(f.read_bytes()).hexdigest(),flush=True)
        fuentes.append(f)
    for m in ['CentroGlobal','ColaInversa']:
        fuentes.append(FASE/'lean'/(m+'.lean'))
    for f in fuentes:
        print(compilar(f,destino,entorno),flush=True)


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--destino',type=Path,required=True)
    p.add_argument('--referencia',type=Path,required=True)
    op=p.parse_args()
    formal(op.destino,op.referencia)
