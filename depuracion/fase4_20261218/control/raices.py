"""Comprueba las raíces firmadas en Z[1/3] y sus reducciones a bits finitos."""
from argparse import ArgumentParser
from fractions import Fraction


def paso(x):
    if x.numerator%2:
        return (3*x+1)/2
    return x/2


def sitio(x, reloj):
    for _ in range(reloj):
        x = paso(x)
    return x


def ensayo(bits):
    for x in map(Fraction, ("-59/27", "-5")):
        assert sitio(x, 3) == -5 and sitio(x-1, 7) == -1
        print("entrada", x, "vecino", x-1)
        cuenta = 0
        for k in range(7, bits+1):
            periodo = 2**k
            r = x.numerator*pow(x.denominator, -1, periodo)%periodo
            assert r%4 == 3
            for indice in range(2):
                n = r+indice*periodo
                a = int(sitio(Fraction(n), 3))+5
                b = int(sitio(Fraction(n-1), 7))+1
                assert a%2**(k-3) == b%2**(k-7) == 0
                sigue = ((n*x.denominator-x.numerator)%(2*periodo) == 0)
                assert (a%2**(k-2) == 0) == sigue == (b%2**(k-6) == 0)
                if k in (7, 15, 16, 32):
                    print("bits", k, "n", n, "continúa" if sigue else "sale")
                cuenta += 1
        print("hijos contrastados", cuenta)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, required=True)
    op = p.parse_args()
    if op.bits < 7:
        p.error("Se requieren al menos siete bits")
    ensayo(op.bits)
