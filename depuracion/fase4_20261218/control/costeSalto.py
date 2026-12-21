"""Ventanas y cola para el representante original 524287 del padre."""
from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction
from pathlib import Path


def techo(x):
    return -(-x.numerator//x.denominator)


def mayor(n, d):
    cociente, resto = divmod(n, d)
    return cociente+(resto != 0)


def intervalos(a, Y, R, P, S, B, L):
    u = Fraction(2**16, 3**16)
    A = u*(Y+1)
    c = u+A*S/(3*P)
    l = A/(3*R)
    k = Fraction(2**(L-16), 3**B)
    d = max(a, techo(k*(A-c-l*L))), techo(k*A)
    t = (c+l*(L+1))/k+Fraction(4, 3)/k**2
    return d, techo(10**15*t)


def enteros(a, Y, R, P, S, B, L):
    q = 3**(16+B)
    izq = 3*P*R*Y-(Y+1)*(S*R+L*P)
    der = (Y+1) << L
    d = max(a, mayor(izq << L, 3*P*R*q)), mayor(der, q)
    n = (3*P*R+(Y+1)*(S*R+(L+1)*P)) << 16
    v = 65536*3**B
    u = (n*v << L) + 4*3**16*P*R*v**2
    return d, mayor(10**15*u, 3*3**16*P*R << (2*L))


def main():
    parser = ArgumentParser(description=__doc__)
    for arg in ["coste", "ventanas", "cola", "tabla", "resultado"]:
        parser.add_argument("--"+arg, type=Path, required=True)
    parser.add_argument("--corte", type=int, required=True)
    parser.add_argument("--reserva", type=int, required=True)
    op = parser.parse_args()
    a = 524287
    Y = 8*3**16-1
    with op.coste.open(encoding="utf-8") as datos:
        filas = [f for f in DictReader(datos) if int(f["representante"]) == a]
    assert len(filas) == 1
    datos = list(map(int, filas[0].values()))
    assert datos[:4] == [a, Y, 2**28, 2**47]
    with op.resultado.open("w", encoding="utf-8") as salida:
        print(*filas[0].keys(), sep=",", file=salida)
        print(*datos, sep=",", file=salida)
    with op.tabla.open("w", encoding="utf-8") as salida:
        print("padre,primer_t,representante,destino16,peso16", file=salida)
        print(a, 0, a, Y, 16, sep=",", file=salida)
    B = op.reserva
    assert B >= 14
    primero = (65536*3**B-1).bit_length()
    assert primero < op.corte
    with op.ventanas.open("w", encoding="utf-8") as salida:
        for L in range(primero, op.corte+1):
            valor = intervalos(*datos, B, L)
            assert valor == enteros(*datos, B, L)
            (u, v), cola = valor
            if L < op.corte:
                print(L, u, v, file=salida)
    with op.cola.open("w", encoding="utf-8") as salida:
        print("padre,corte,colax10a15", file=salida)
        print(a, op.corte, cola, sep=",", file=salida)


if __name__ == "__main__":
    main()
