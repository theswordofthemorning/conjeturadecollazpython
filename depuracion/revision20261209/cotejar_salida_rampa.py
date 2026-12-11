"""Comprueba con enteros encuentros después de una subida y un bloque de divisiones."""

import argparse
from fractions import Fraction

from cotejar_brecha import paso


def comprobar(k, cantidad):
    t = 1
    while 3**t <= 2**(t+k):
        t += 1
    pendiente = Fraction(3**t, 2**(t+k))
    assert 1 < pendiente < Fraction(3, 2)
    u = pow(3, -t, 2**k)
    while (2**t*u - 1) % 3:
        u += 2**k
    periodo_u = 3 * 2**k
    primero = None
    aciertos = 0
    for i in range(cantidad):
        m = 2**t*(u + i*periodo_u) - 1
        x = m
        for _ in range(t):
            assert x % 2 == 1
            x = paso(x)
            assert x > m
        for j in range(1, k+1):
            assert x % 2 == 0
            x = paso(x)
            assert x > m and x % 3 == (1 if j % 2 else 2)
        a = (2*x - 1)//3
        assert paso(a) == x
        assert (a < m) == ((3 - 2*pendiente)*(m+1) > 2 - Fraction(1, 2**(k-1)))
        if a < m:
            aciertos += 1
            if primero is None:
                primero = m, a
    assert aciertos and primero is not None
    return t, aciertos, primero


def cotejar_mitad(bits):
    aciertos = 0
    casos_por_t = {}
    for m in range(3, 2**bits, 2):
        x, t = m, 0
        while x % 2:
            t += 1
            x = paso(x)
        u = (m+1) >> t
        assert (x % 4 == 0) == (pow(3, t, 4)*u % 4 == 1)
        if x % 4:
            continue
        alumno = (m-1)//2
        for _ in range(t+1):
            alumno = paso(alumno)
        assert alumno == paso(paso(x))
        if t >= 4:
            assert alumno > m
        aciertos += 1
        casos_por_t[t] = casos_por_t.get(t, 0) + 1
    for t in range(1, bits-1):
        assert casos_por_t[t] == 2**(bits-t-2)
    return aciertos


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--pares", required=True, type=int)
    parser.add_argument("--representantes", required=True, type=int)
    parser.add_argument("--bits", required=True, type=int)
    args = parser.parse_args()
    if args.pares < 2 or args.representantes < 1 or args.bits < 3:
        parser.error("Se requieren dos divisiones, un representante y al menos tres bits.")
    print("Semillas con la identidad de la mitad en el período:", cotejar_mitad(args.bits))
    for k in range(2, args.pares+1, 2):
        t, aciertos, (m, a) = comprobar(k, args.representantes)
        print("impares", t, "divisiones", k, "encuentros", aciertos, "primer m y a", m, a)
