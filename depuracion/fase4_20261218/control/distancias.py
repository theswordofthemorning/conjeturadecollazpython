"""Vecinos de Farey para un ciclo de enteros positivos por encima de X."""
from argparse import ArgumentParser
from math import gcd
from fractions import Fraction


def logaritmo(x):
    r = (x-1)/(x+1)
    assert 0 < r < 1
    z = 2*r
    base = Fraction()
    for j in range(64):
        base += z/(2*j+1)
        z *= r*r
    return base, base+z/(129*(1-r*r))


def vecinos(x):
    # Invariantes a/b < log_2 3, c/d > log_2(3+1/x), bc−ad=1.
    a, b, c, d = 1, 1, 2, 1
    l2, h2 = logaritmo(Fraction(2))
    l3, h3 = logaritmo(Fraction(3))
    l4, h4 = logaritmo(Fraction(3*x+1, x))
    while True:
        u, v = a+c, b+d
        if u*h2 < v*l3:
            a, b = u, v
        elif v*h4 < u*l2:
            c, d = u, v
        else:
            assert v*h3 < u*l2 and u*h2 < v*l4
            assert b*c-a*d == 1 and gcd(u, v) == 1
            assert a*h2 < b*l3 and d*h4 < c*l2
            return a, b, c, d, u, v


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--pisos", type=int, nargs="+", required=True)
    op = p.parse_args()
    assert min(op.pisos) >= 2
    print("X,a,b,c,d,longitud_admisible,impares_admisibles")
    for x in op.pisos:
        print(x, *vecinos(x), sep=",", flush=True)
