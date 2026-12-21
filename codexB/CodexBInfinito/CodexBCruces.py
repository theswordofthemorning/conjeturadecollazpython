"""Contraste de la recurrencia entera de CodexBKraft y de los residuos."""
from functools import cache
from fractions import Fraction as F
from pathlib import Path


@cache
def entero(n, w):
    # a=2^(18+l), b=3^w, m=max(17-w, 0), n=200-l.
    a, b = 2**(218-n), 3**w
    if a < b:
        return a*a*12**n if w >= 17 else 0
    if n == 0:
        return b*b
    t = 3*entero(n-1, w)+entero(n-1, w+1)
    assert t <= b*b*12**n
    return t


def cruces():
    vistos = set()
    for l in Path('CodexBCruces.txt').read_text().splitlines():
        q, c, r = l.split()
        q = int(q)
        assert F(c)+F(r) == F(entero(200, q), (2**18)**2*12**200)
        vistos.add(q)
    assert vistos == set(range(2, 12))
    print('Cruces simultáneos a profundidad 200', len(vistos))


def ruta(x, d):
    bits = []
    for _ in range(d):
        bits.append(x % 2)
        x = (3*x+1)//2 if x % 2 else x//2
    return x, bits


def columnas():
    n = 0
    for d in range(1, 9):
        for y in range(2**d):
            z, bits = ruta(y, d)
            p = sum(bits)
            for k in (3, 8, 21):
                # Al aumentar el trito libre en una unidad, la entrada
                # del sufijo se desplaza en 2^k.
                base = z + (3**p)*17 - 1
                legales = 0
                for b in range(3**p):
                    v = base+2**k*b
                    s = v
                    for bit in reversed(bits):
                        if bit:
                            if s % 3 != 2:
                                s = None
                                break
                            s = (2*s-1)//3
                        else:
                            s *= 2
                    assert (s is not None) == (v % 3**p == z % 3**p)
                    if s is not None:
                        assert ruta(s, d) == (v, bits)
                        legales += 1
                    n += 1
                assert legales == 1
    print('Inversiones comprobadas por dos vías', n)


if __name__ == '__main__':
    assert __debug__
    cruces()
    columnas()
