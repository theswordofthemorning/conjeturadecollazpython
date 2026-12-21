"""Comprobación por rachas y elección de v dígito a dígito."""
from argparse import ArgumentParser
from csv import reader
from pathlib import Path


def dos(x):
    return (x & -x).bit_length()-1


def calcular(z, b, n):
    u = z
    w = 0
    for _ in range(16):
        w += u % 2
        u = u//2+(u % 2)*(u+1)
    base = 3**(w+b)
    a = u+1
    v = 0
    for i in range(n):
        if a % 2:
            a += base
            v += 1 << i
        a //= 2
    assert a*2**n == u+1+base*v
    x = z+65536*3**b*v
    assert dos(u+base*v+1) >= n
    cuenta = peso = 0
    y = x
    primer = None
    while y != 1:
        if y & 1:
            k = dos(y+1)
            y = 3**k*((y+1) >> k)-1
            peso += k
        else:
            k = dos(y)
            if primer is None and y >> k < x:
                baja = (y//x).bit_length()
                assert 1 <= baja <= k and (y >> baja) < x <= (y >> (baja-1))
                primer = cuenta+baja, peso
            y >>= k
        cuenta += k
    assert primer and primer[0] > n+16
    return w, v, x.bit_length(), *primer, cuenta, peso


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tabla", type=Path, required=True)
    parser.add_argument("--bits", type=int, required=True)
    parser.add_argument("--reserva", type=int, required=True)
    op = parser.parse_args()
    with op.tabla.open(encoding="utf-8") as datos:
        registros = reader(datos)
        next(registros)
        print("padre,peso16,v,bits,bajada,peso_bajada,uno,peso_uno")
        for fila in registros:
            r, t = map(int, fila[:2])
            print(r, *calcular(r+589824*t, op.reserva, op.bits), sep=",")


if __name__ == "__main__":
    main()
