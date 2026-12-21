"""Codex B. Coste uniforme de aumentar la precisión después de U."""
from argparse import ArgumentParser
from decimal import Decimal, getcontext
from fractions import Fraction
from math import comb
from pathlib import Path


def prefijos(n):
    # Programación por último bit. El primer índice admisible es piso.
    s, p, tres = [1], 0, 1
    yield 1
    for i in range(1, n+1):
        if tres <= 1 << i:
            p += 1
            tres *= 3
        assert tres//3 < 1 << i < tres
        s = [0]*p+[s[k-1]+s[k] for k in range(p, i)]+[s[-1]]
        yield sum(s)


def primeras_salidas(n):
    # Descomposición en prefijo que cruza por primera vez y cola libre.
    total, piso, tres = 1, 0, 1
    yield total
    perdidas = []
    for i in range(1, n+1):
        total *= 2
        if tres <= 1 << i:
            # Si se cruza en i, se cae desde el piso anterior con un cero.
            w = piso
            sale = comb(i, w) - sum(a*comb(i-j, w-b) for j, b, a in perdidas)
            assert sale > 0
            total -= sale
            perdidas.append((i, w, sale))
            piso += 1
            tres *= 3
        yield total


def resto(j, n, b):
    assert n > b >= 0
    # k=techo((e-b) log_2 3), k>31(e-b)/20 y d<J+2e.
    # La proporción con w>63k/100 es <= (29/30)^k < (19/20)^(e-b).
    assert 3**63 < 2**100 and 2**31 < 3**20
    assert Fraction(4, 3)**100 * Fraction(3, 5)**63 < Fraction(29, 30)**100
    assert Fraction(29, 30)**31 < Fraction(19, 20)**20
    # 1+techo(d/3) <= (j+5+2e)/3. El factor de la cuadrícula es <2.
    return Fraction(40*(j+5+2*n+38), 3)*Fraction(19, 20)**(n-b)


def decimal(r):
    getcontext().prec = 24
    return Decimal(r.numerator)/r.denominator


def resultado(j, n, desde, comprobacion, fijos=2):
    assert j > 0 and 0 <= fijos <= desde < n-1
    alto = (3**(n-1-fijos)).bit_length()
    a = list(prefijos(alto))
    b = list(primeras_salidas(alto))
    assert a == b
    if comprobacion:
        with comprobacion.open("w", encoding="ascii", newline="") as f:
            print("k,A", file=f)
            for i, v in enumerate(a):
                print(i, v, sep=",", file=f)
    t = resto(j, n, fijos)
    print("J", j, "tritos fijos de x", fijos, "cola geométrica desde", n, "cota", decimal(t))
    print("Dos recuentos iguales hasta", alto)
    print("U, cota superior de la masa de primeros pases con exceso >U")
    for e in range(n-1, desde, -1):
        m, columnas = 3**e, 3**(e-fijos)
        k = columnas.bit_length()
        assert (1 << (k-1)) < columnas < 1 << k
        d = j+m.bit_length()-1
        assert k <= d
        if (3 << (d-j)) >= 2*m:
            # El error aditivo satisface 5C <= d+2 por telescopio.
            t += Fraction((1+(d+6)//5)*a[k], columnas)
        if e-1 in {desde, 64, 80, 96, 112, 128, 160, 192, 224, 256, 320, 373, 384, 448}:
            print(e-1, decimal(t))
    return t


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--fecha", type=int, required=True)
    p.add_argument("--cola", type=int, required=True)
    p.add_argument("--desde", type=int, required=True)
    p.add_argument("--tabla", type=Path)
    p.add_argument("--fijos", type=int, default=2)
    op = p.parse_args()
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    resultado(op.fecha, op.cola, op.desde, op.tabla, op.fijos)
