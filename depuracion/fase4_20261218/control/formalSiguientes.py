"""Comprueba el cierre y los plazos que no figuraban entre los de F4-224."""
from argparse import ArgumentParser
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import csv
import os
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from formalGiro import BASE, FASE, compilar, ejecutar, escribir_grupo


def formal(op):
    destino = op.destino.resolve()
    destino.mkdir(exist_ok=False)
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    print(ejecutar(['lean', '--version'], destino, entorno).strip(), flush=True)
    nombres = ['UnSigno', 'FranjaPalabras', 'IntervaloVisita', 'UltimoImpar',
               'PrecioLibre', 'FinDeRacha', 'BandasLibres', 'MinimoAbierto']
    for p in [*BASE, *(FASE/'lean'/(n+'.lean') for n in nombres)]:
        print(compilar(p, destino, entorno), flush=True)
    with op.tabla.open(encoding='utf-8') as f:
        datos = [tuple(int(v[c]) for c in ('padre','t','primer_descenso','rechazo'))
                 for v in csv.DictReader(f)]
    assert all(0 < r < 589824 and 0 <= t < 2**35 for r,t,_,_ in datos)
    assert len(set((r,t) for r,t,_,_ in datos)) == len(datos) == 1502
    fuentes = [escribir_grupo(destino, i//50, datos[i:i+50]) for i in range(0, len(datos), 50)]
    with ThreadPoolExecutor(max_workers=op.trabajos) as cola:
        for salida in cola.map(lambda p: compilar(p, destino, entorno), fuentes):
            print(salida, flush=True)
            print(salida.splitlines()[0], file=sys.stderr)
    print(f'{len(fuentes)} grupos, {len(datos)} filas')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--destino', type=Path, required=True)
    p.add_argument('--tabla', type=Path, required=True)
    p.add_argument('--trabajos', type=int, required=True)
    formal(p.parse_args())
