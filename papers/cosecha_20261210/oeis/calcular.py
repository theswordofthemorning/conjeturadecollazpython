"""Valores de las dos sucesiones. Requiere Python 3, sin dependencias."""
import argparse
from collections import defaultdict


def paso(y, s):
    return ((3*y+1)//2, s+1) if y % 2 else (y//2, s)


def siguiente(bloque):
    segundo = [paso(y+3**s, s) for y, s in bloque]
    return [paso(y, s) for y, s in bloque] + segundo


def contar(bloque):
    extremos = {}
    cambios = defaultdict(int)
    for x, etiqueta in enumerate(bloque):
        if etiqueta in extremos:
            extremos[etiqueta][1] = x
        else:
            extremos[etiqueta] = [x, x]
    for primero, ultimo in extremos.values():
        if primero < ultimo:
            cambios[primero+1] += 1
            cambios[ultimo+1] -= 1
    nivel = maximo = 0
    for corte in sorted(cambios):
        nivel += cambios[corte]
        maximo = max(nivel, maximo)
    return len(extremos), len(extremos)+maximo


def cotejo(k, a, m):
    def directa(x):
        y, s = x, 0
        for _ in range(k):
            y, s = paso(y, s)
        return y, s
    n = 2**k
    if k <= 16:
        assert len({directa(x) for x in range(n)}) == a
    if k <= 9:
        ambas = [directa(x) for x in range(2*n)]
        assert max(len(set(ambas[i:i+n])) for i in range(n)) == m


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--hasta', type=int, required=True)
    args = p.parse_args()
    if args.hasta < 0:
        p.error('El último índice debe ser no negativo.')
    bloque = [(0, 0)]
    for k in range(args.hasta+1):
        a, m = contar(bloque)
        cotejo(k, a, m)
        print(k, a, m)
        if k < args.hasta:
            bloque = siguiente(bloque)
