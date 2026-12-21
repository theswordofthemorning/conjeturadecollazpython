"""Ensayo sobre los 6800 padres. La duración cero significa desacuerdo inmediato."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path


def paso(n):
    return n//2 if n%2 == 0 else (3*n+1)//2


def imitar(x, g):
    tiempo = 0
    while x%2 == g%2:
        x, g = paso(x), paso(g)
        tiempo += 1
    return tiempo, x, g


def ciudad(ruta, periodos):
    padres = [int(f.split()[0]) for f in ruta.read_text().splitlines()]
    assert len(set(padres)) == len(padres) == 6800
    fechas = {31: Counter(), 123: Counter()}
    caminos = Counter()
    otros = 0
    for r in padres:
        for t in range(periodos):
            n = 589824*t+r
            u, v = n, n-1
            for _ in range(3):
                u = paso(u)
            for _ in range(7):
                v = paso(v)
            a, x, g = imitar(u, -5)
            b, y, f = imitar(v, -1)
            if a < 4:
                assert n%128 not in fechas
                otros += 1
                continue
            assert n%128 in fechas and 3+a == 7+b and f == -1
            factor = 3 if n%128 == 31 else 9
            assert 16*(v+1) == factor*(u+5)
            exponente = a//3-4+(1 if factor == 9 else 0)+1
            assert (x-g)*3**max(0, exponente) == (y+1)*3**max(0, -exponente)
            fechas[n%128][3+a] += 1
            caminos[g, exponente] += 1
    print("pares", len(padres)*periodos, "otras ramas", otros)
    for clase, cuenta in fechas.items():
        print("resto", clase, "total", sum(cuenta.values()), "fechas", sorted(cuenta.items()))
    print("fase en la salida y diferencia entre exponentes", sorted(caminos.items()))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", required=True, type=Path)
    p.add_argument("--periodos", required=True, type=int)
    op = p.parse_args()
    if op.periodos < 1:
        p.error("Elegir un número positivo de períodos")
    ciudad(op.padres, op.periodos)
