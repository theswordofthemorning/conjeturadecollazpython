"""Extremos de la ventana racional y cotas de peso, con enteros."""
import argparse
from fractions import Fraction

from control_regreso_total import exigir, paso
from reloj_terminales import extremo, F, recorrido

V = 3*2**31


def ventana():
    inferior = Fraction(0)
    superior = Fraction(1)
    exigir((3*V+1)**8 < 2**13*V**8, V)
    while True:
        e = inferior.numerator+superior.numerator
        p = inferior.denominator+superior.denominator
        exigir(7*p < 24*V, p)
        a, b = 3**p, 2**(e+p)
        if a > b:
            inferior = Fraction(e, p)
        elif b*(24*V-7*p) > a*(24*V):
            superior = Fraction(e, p)
        else:
            exigir(b*24*V <= a*(24*V+7*p), (e, p))
            break
    print("Extremos e/p", inferior, superior)
    print("Suma de numeradores y denominadores", e, p)
    exigir((e, p) == (111457, 190537), (e, p))
    return e


def tabla(h, e):
    H = 6*h//5
    techo = Fraction(81*(2 << h)-60, V-1)*Fraction(3, 2)**H
    b = 0
    while techo >= Fraction(4, 3):
        techo *= Fraction(3, 4)
        b += 1
    exigir(b > 0 and 1 <= techo < Fraction(4, 3), h)
    r = (e+b-1)//b
    exigir((r-1)*b < e <= r*b, h)
    print(h, H, b, r)


def hasta_uno(x, maximo):
    a, e = x, 0
    for _ in range(maximo):
        if a == 1:
            return e
        e += a % 2 == 0
        a = paso(a)
    raise ArithmeticError(x)


def comparar(x, maximo):
    # Primera llegada a 1, sin añadir esperas en la lista.
    s, i = extremo(x, True)
    origen = s
    for _ in range(maximo):
        if s == 1:
            return origen, i, hasta_uno(x, maximo)
        s, coste = extremo(F(s)//2, True)
        i += 1+coste
    raise ArithmeticError((x, origen))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--alturas", nargs="+", type=int, required=True)
    p.add_argument("--maximo", type=int, required=True)
    p.add_argument("--origenes", nargs="+", type=int, required=True)
    args = p.parse_args()
    if min(args.alturas) < 26 or min(args.origenes) < 1 or args.maximo < 1:
        p.error("alturas desde 26, orígenes y máximo positivos")
    e = ventana()
    for h in args.alturas:
        tabla(h, e)
    print("x inicial hora_lista pares_hasta_uno primer_plazo_con_hoja_uno")
    for x in args.origenes:
        s, i, j = comparar(x, args.maximo)
        exigir(j-i == (0 if x == 1 else 1 if x in (2, 4) else 2), (x, i, j))
        a, pares, primero = x, 0, None
        for H in range(args.maximo):
            J = pares+extremo(a, False)[1]
            llega = 1 in recorrido(x, H)[0]
            exigir(llega == (i <= J), (x, H))
            if llega and primero is None:
                primero = H
            if a == 1:
                break
            pares += a % 2 == 0
            a = paso(a)
        exigir(primero is not None, x)
        print(x, s, i, j, primero)


if __name__ == "__main__":
    main()
