"""Control directo e independiente de las dos parejas de la clase 11."""

import argparse


def iterar(n, k):
    for _ in range(k):
        if n % 2:
            n = (3*n+1)//2
        else:
            n //= 2
    return n


def comprobar(u):
    for v in [u, 4*u+1]:
        a, b = 960*v+506, 135*v+71
        assert a % 15 == b % 15 == 11
        assert iterar(9*a+2, 6) == 9*b+2
        assert iterar(120*v+63, 1) == iterar(a, 4)
        assert iterar(90*v+47, 1) == b
    assert a == 3840*u+1466 and b == 540*u+206 and b < a
    assert iterar(a, 8) == iterar(b, 2) == 405*u+155
    assert iterar(3840*u+63, 8) == iterar(2880*u+47, 6) == 10935*u+182


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("cantidad", type=int)
    args = opciones.parse_args()
    for indice in range(args.cantidad):
        comprobar(indice)
    for indice in (2**80, 2**255-1):
        comprobar(indice)
    print("Par de la clase 11 y familia de 63 comprobados en", args.cantidad+2, "índices.")
