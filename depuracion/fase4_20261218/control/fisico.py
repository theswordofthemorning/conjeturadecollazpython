"""Control independiente del paso 46 con orígenes físicos y precios por inversión."""
from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


@lru_cache(None)
def precio(x, d):
    mejor = Fraction(1)
    cola = [(x, 0, 0)]
    while cola:
        y, j, e = cola.pop()
        mejor = max(mejor, Fraction(3**e, 2**j))
        if e == d or 2**(j+1) >= 3**d or y%3 == 0:
            continue
        cola.append((2*y, j+1, e))
        if y%3 == 2:
            cola.append(((2*y-1)//3, j+1, e+1))
    return mejor


@lru_cache(None)
def sigue(x, w, j, s):
    p = precio(x, 6)
    if s == 0:
        p = max(p, 3*precio(x//3, 5))
    else:
        p = max(p, precio(3*x+x%3, 7)/3)
    return 3**w*p.denominator >= (1 << j)*p.numerator


def directo(r, k, h, bolsa):
    # La entrada de k=0 se lee directamente en T^19.
    # Al levantar se contrasta T^19+5 con 2*8^k, de abajo hacia arriba.
    t0 = 0
    paso = 1
    for bit in range(3*k+6):
        n = r+589824*t0
        for _ in range(16):
            n = n//2 if n%2 == 0 else (3*n+1)//2
        if bit < 3:
            aplica = ((n-6)//paso)%2
        else:
            for _ in range(3):
                n = n//2 if n%2 == 0 else (3*n+1)//2
            aplica = ((n+5-2*8**k) >> (bit-3))%2
        t0 += paso*aplica
        paso *= 2
    cuenta = 0
    por_signo = [0, 0]
    for t in range(t0, 1 << (h-16), paso):
        y, w = r+589824*t, 0
        camino = []
        for j in range(h+1):
            if j >= 30:
                camino.append((j, y, w))
            if j == 19+3*k:
                assert y%8 == 5
            w += y%2
            y = y//2 if y%2 == 0 else (3*y+1)//2
        for final in (0, 1):
            s = final
            for j, y, w in reversed(camino):
                if j < h and y%3 == 1:
                    s = y%2
                if j == 22+3*k:
                    lado = s
                if j == 30:
                    cuenta += bolsa[s]
                    por_signo[lado] += 1
                elif not sigue(y%729, w, j, s):
                    break
    assert por_signo[0] == 0
    print(r, k, t0, *por_signo, cuenta, sep=",")
    return cuenta


def verificar(cortes, ganancia, h):
    total = 0
    with cortes.open() as f:
        print("r,k,t0,izquierda,derecha,nuevas")
        for fila in DictReader(f):
            r, k = int(fila["r"]), int(fila["k"])
            if k >= 3:
                bolsa = [int(fila["signo0"]), int(fila["signo1"])]
                total += directo(r, k, h, bolsa)
    with ganancia.open() as f:
        esperado, = [int(a["nuevas"]) for a in DictReader(f) if int(a["H"]) == h]
    assert total == esperado
    print("Coinciden", h, total)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--cortes", type=Path, required=True)
    p.add_argument("--ganancia", type=Path, required=True)
    p.add_argument("--h", type=int, required=True, choices=(46, 47, 48))
    op = p.parse_args()
    verificar(op.cortes, op.ganancia, op.h)
