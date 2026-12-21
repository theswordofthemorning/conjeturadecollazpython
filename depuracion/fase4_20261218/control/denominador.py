"""Reconstrucción de cada vuelta candidata con su término independiente primitivo."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product
from math import gcd


def origen(bits):
    constante = 0
    for i, b in enumerate(bits):
        if b:
            constante = 3*constante + 2**i
    return Fraction(constante, 2**len(bits) - 3**sum(bits))


def mapa(x, termino):
    return (3*x+termino)//2 if x%2 else x//2


def ensayar(tope):
    for k in range(1, tope+1):
        resumen = Counter()
        for bits in product(range(2), repeat=k):
            if not any(bits):
                continue
            r = origen(bits)
            d = r.denominator if r > 0 else -r.denominator
            x = abs(r.numerator)
            assert gcd(d, 6) == 1
            resumen[(d > 0, abs(d) == 1)] += 1
            for i, b in enumerate(bits):
                assert x > 0 and x%2 == b and gcd(x, d) == 1
                assert origen(bits[i:]+bits[:i]) == Fraction(x, d)
                x = mapa(x, d)
            assert x == abs(r.numerator)
        print("k", k, "d=1", resumen[True, True], "d>1", resumen[True, False],
              "d=-1", resumen[False, True], "d<-1", resumen[False, False])
    for palabra in ("1110000", "1100100", "110"):
        bits = tuple(map(int, palabra))
        r = origen(bits)
        x, d = abs(r.numerator), r.denominator if r > 0 else -r.denominator
        valores = [x]
        for _ in bits:
            valores.append(mapa(valores[-1], d))
        print(palabra, "d", d, "vuelta", *valores)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tope", type=int, required=True)
    op = p.parse_args()
    if op.tope < 1:
        p.error("Elegir al menos un paso")
    ensayar(op.tope)
