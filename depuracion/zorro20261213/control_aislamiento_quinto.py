"""Contar una clase por CRT y contrastarla en ambos extremos por inversión."""
import argparse

from contraste_franja_tardia import entradas
from control_regreso_total import exigir
from reloj_terminales import F


def exponente(E):
    return (17*E+30)//7+1


def progresion(h, E):
    M = 3**exponente(E)
    b = 2**(E+4)
    # x+1 tiene orden E+2, y F(x)=3 módulo 4.
    a = (2**(E+2)*pow(3, -E-1, 4)-21)*pow(81*M, -1, b) % b
    paso = M*b
    inicio = 2**h+(M*a-2**h) % paso
    cantidad = (2**(h+1)-1-inicio)//paso+1
    return inicio, paso, cantidad


def controlar(h, E, invertir):
    p, paso, n = progresion(h, E)
    N = 2**(h+1)
    exigir(2**h <= p < 2**h+paso and p+(n-1)*paso < N <= p+n*paso, h)
    if h >= 100000 and E == h//5:
        exigir(n**100 >= 2**(3*h), h)
    extremos = sorted({p, p+(n-1)*paso}) if n else []
    for x in extremos:
        y = 81*x+20
        exigir(x % 8 == (3 if E else 7) and x % 3**exponente(E) == 0, E)
        exigir((y+1) % 2**(E+3) == 2**(E+2), E)
        exigir(pow(3, E+2, 4)*((y+1) >> (E+2)) % 4 == 3, E)
        if invertir:
            exigir(F(y) % 4 == 3 and not entradas(x, E), (h, E, x))
    if invertir:
        print('inversión', h, E, exponente(E), n, *extremos, flush=True)
    else:
        print('recuento', h, E, exponente(E), n.bit_length(), len(extremos), flush=True)


def borde(E):
    # Conservar el comienzo binario, pero omitir la condición ternaria.
    h = 5*E+25
    p, paso, n = progresion(h, E)
    exigir(n > 0, E)
    q = p+2**(E+4)
    exigir(q < 2**(h+1) and q % 3 and F(81*q+20) % 4 == 3, E)
    otros = entradas(q, E)
    menores = [v for v in otros if v < 2*q+1]
    print('sin clase', h, E, q, len(otros), min(otros.values(), default=-1),
          min((otros[v] for v in menores), default=-1), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--maximo', type=int, required=True)
    parser.add_argument('--alturas', type=int, nargs='+', required=True)
    parser.add_argument('--bordes', type=int, nargs='+', required=True)
    args = parser.parse_args()
    exigir(0 <= args.maximo and min(args.alturas) >= 1 and min(args.bordes) >= 1, args)
    for E in range(args.maximo+1):
        controlar(5*E+25, E, True)
    for h in args.alturas:
        controlar(h, h//5, False)
    for E in args.bordes:
        borde(E)
