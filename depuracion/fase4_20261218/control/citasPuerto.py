"""Peticiones que contienen los doce prefijos completos y las de F4-241."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from repartirRamas import Profunda, leer, escribir


def nuevas(args):
    m = {a['binario']: a['modo'] for a in leer(args.evidencia/'avisos.csv')}
    q = Profunda(args)
    fichas = []
    for a in leer(args.evidencia/'sociosCompletos.csv'):
        r, j, x = (a[k] for k in ('padre', 'j', 'origen'))
        q.pedidos.clear()
        q.prefijo(x, j, m[r % 65536])
        clave, = q.pedidos
        assert clave[0] == j
        fichas.append((r, *clave))
    return fichas


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('inversas', 'evidencia', 'fichas', 'pedidos'):
        p.add_argument('--'+campo, type=Path, required=True)
    p.set_defaults(tritos=13, respuestas=None)
    args = p.parse_args()
    extras = nuevas(args)
    escribir(args.fichas, 'padre j w z marca', extras)
    filas = {tuple(map(int, l.split())) for l in args.pedidos.read_text(encoding='utf-8').splitlines()}
    assert len(filas) == 38257 and len(extras) == 12
    for fila in sorted(filas | {a[1:] for a in extras}, reverse=True):
        if fila[0] > 68:
            print(*fila)
