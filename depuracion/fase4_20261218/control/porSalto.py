"""Cotejo por clausura de las órbitas menores en la fila de 524287."""
from argparse import ArgumentParser


def T(x):
    return x//2+(x % 2)*(x+1)


def aplicar(x, n):
    for _ in range(n):
        x = T(x)
    return x


def banda(x, Y):
    c, k = Y+1, 1
    while x >= c:
        c *= 3
        k *= 2
    return c-x <= k


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--origen", type=int, required=True)
    parser.add_argument("--hasta", type=int, required=True)
    op = parser.parse_args()
    a = op.origen
    assert a == 524287 and op.hasta >= 19
    Y = aplicar(a, 16)
    vistos = {1, 2}
    total = mayor = record = 0
    for z in range(2, a):
        x, n = z, 0
        while x >= z:
            n += 1
            x = T(x)
        total += n
        if n > mayor:
            mayor, record = n, z
        x = z
        while x not in vistos:
            vistos.add(x)
            x = T(x)
    assert max(vistos) < 3**4*(Y+1)-16
    assert {x for x in vistos if banda(x, Y)} == {3*Y+2}
    x, i = a, 0
    impactos = []
    while x >= a:
        if banda(x, Y):
            impactos.append((x, i))
        x = T(x)
        i += 1
    assert impactos == [(Y, 16)] and (i, x) == (56, 364028)
    assert 65536*(Y+1) <= (a+1)*3**16
    x, j = a, 0
    while x not in vistos:
        x = T(x)
        j += 1
    assert j == 21
    print("caida_maxima,primero,pasos,sitios,cima,primer_j,destino")
    print(mayor, record, total, len(vistos), max(vistos), j, x, sep=",")
    for s in range(16, op.hasta+1):
        for u in (1, 3):
            v = ((2**(s-16)*u-(a+1)//65536)*pow(3, -373, 2**(s-14))) % 2**(s-14)
            x = a+65536*3**373*v
            assert (x+1) % 2**(s+2) == u*2**s
            U = aplicar(x, s)
            y = 459759+2**38*3**359*v
            assert 0 < y < x and aplicar(y, 22) == 3*x+2
            assert U % 2 == 0 and U % 3 == 2 and T(U) > x
            z, d = (x-1, s+2) if U % 4 == 0 else (y, s+24)
            assert aplicar(z, d) == aplicar(x, s+2)


if __name__ == "__main__":
    main()
