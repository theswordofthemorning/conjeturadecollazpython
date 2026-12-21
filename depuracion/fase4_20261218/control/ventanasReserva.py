"""Acotar por padre y longitud los centros que obligan a mirar al socio."""
from argparse import ArgumentParser
from collections import defaultdict
from csv import DictReader
from fractions import Fraction
from pathlib import Path


def techo(x):
    return -(-x.numerator//x.denominator)


def fusion(intervalos):
    inicio = final = 0
    for u, v in sorted(intervalos):
        if v <= u:
            continue
        if final < u:
            if inicio < final:
                yield inicio, final
            inicio = u
        final = max(v, final)
    if inicio < final:
        yield inicio, final


def precios(tabla, costes):
    with costes.open(encoding="utf-8") as entrada:
        por_a = {int(d["representante"]): list(map(int, d.values()))
                 for d in DictReader(entrada)}
    assert len(por_a) == 6800
    with tabla.open(encoding="utf-8") as entrada:
        for fila in DictReader(entrada):
            padre, _, a, Y, W = map(int, fila.values())
            z, y, R, P, S = por_a.pop(a)
            assert (a, Y) == (z, y) and 11 <= W <= 16 and Y > a > 2
            factor = Fraction(65536, 3**W)
            A = factor*(Y+1)
            # C(L) = constante + lineal*L.
            constante = factor+A*S/(3*P)
            lineal = A/(3*R)
            yield padre, a, A, constante, lineal
    assert not por_a


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tabla", type=Path, required=True)
    parser.add_argument("--costes", type=Path, required=True)
    parser.add_argument("--reserva", type=int, required=True)
    parser.add_argument("--tolerancia", type=Fraction, required=True)
    parser.add_argument("--salida", type=Path, required=True)
    parser.add_argument("--detalle", type=Path, required=True)
    op = parser.parse_args()
    assert op.reserva >= 2 and 0 < op.tolerancia < 1
    numerador = 65536*3**op.reserva
    inicio = (numerador-1).bit_length()
    por_plazo = defaultdict(list)
    print("padre,corte,colax10a15")
    with op.detalle.open("w", encoding="utf-8") as datos:
        for r, a, A, c, d in precios(op.tabla, op.costes):
            L = inicio
            while True:
                escala = Fraction(2**L, numerador)
                cola = (c+d*(L+1))/escala+Fraction(4, 3)/escala**2
                if cola < op.tolerancia:
                    break
                u = max(a, techo((A-c-d*L)*escala))
                v = techo(A*escala)
                por_plazo[L].append((u, v))
                print(L, u, v, r, file=datos)
                L += 1
            print(r, L, techo(10**15*cola), sep=",")
    with op.salida.open("w", encoding="utf-8") as salida:
        for L, tramos in sorted(por_plazo.items()):
            for u, v in fusion(tramos):
                print(L, u, v, file=salida)


if __name__ == "__main__":
    main()
