"""Cota de obstrucción con tritos fijos por longitudes de rachas."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader, writer
from functools import lru_cache
from math import comb
from pathlib import Path


def cabeceras(f):
    for a in DictReader(f):
        r, t, x, z, w = (int(v) for v in a.values())
        assert x == r+589824*t and 0 <= t <= 4
        k, y = 0, x
        for i in range(1, 17):
            k += y % 2
            y = (3*y+1 if y % 2 else y)//2
            assert 3**k > 2**i
        assert (k, y) == (w, z) and 11 <= w <= 16
        descuento = max(i for i in range(w+1)
                        if (z+1) % 3**i == 0 and 3**(w-i) >= 2**(16-i))
        yield w, descuento


@lru_cache(maxsize=None)
def racha(s):
    n = 1
    while 3**n <= 2**(n+s):
        n += 1
    assert 3**(n-1) <= 2**(n-1+s)
    return n


def cuentas(l, u, w, a):
    c = (3**u).bit_length()-1-u
    s = 16-w+c
    assert s > 0 and 2**(u+c) <= 3**u < 2**(u+c+1)
    n0 = max(0, racha(s)-a)
    total, k, n = 0, 0, l
    while n >= k:
        total += comb(n, k)
        n -= n0 if k == 0 else racha(s+k)
        k += 1
    return n0, racha(s+1), k-1, total


def comprobar(op):
    with op.tabla.open(encoding='utf-8') as f:
        grupos = Counter(cabeceras(f))
    assert sum(grupos.values()) == 6800 and (11, 0) in grupos
    with op.salida.open('w', encoding='utf-8', newline='') as f:
        out = writer(f, lineterminator='\n')
        out.writerow('nivel peso descuento padres primera segunda ceros palabras'.split())
        for b in range(op.tritos+1):
            for (w, a), q in sorted(grupos.items()):
                out.writerow((b, w, a, q, *cuentas(op.bits, b+2, w, a)))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('tabla', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    for campo in ('bits', 'tritos'):
        p.add_argument('--'+campo, type=int, required=True)
    comprobar(p.parse_args())
