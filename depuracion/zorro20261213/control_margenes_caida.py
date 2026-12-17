"""Comparadores de entropía y márgenes enteros del corte único."""
import argparse
from fractions import Fraction
from math import gcd, lcm

from control_regreso_total import exigir


def techo(x):
    return -((-x.numerator)//x.denominator)


def comparar():
    exigir(3**971 < 2**1539 and 2**1054 < 3**665, "pendiente")
    exigir(19**125000*7**78866 < 2**118745*7**125000*12**78866, "coste")
    for a, b, numerador, denominador in [(165013, 200000, 66887, 100000),
                                         (2011, 5000, 97222, 100000)]:
        n = lcm(b, denominador//gcd(numerador, denominador))
        r = n*a//b
        w = n*numerador//denominador
        exigir(2**w*a**r*(b-a)**(n-r) < b**n, (a, b))
        print("entropía en", Fraction(a, b), "mayor que", Fraction(numerador, denominador),
              "exponente común", n)


def margenes(h):
    i = 39*h//100
    k = h-i-3
    l = techo(Fraction(2011*k, 5000))
    L = 89887*h//100000
    W = techo(Fraction(28*(h+1), 25))+3
    H = h.bit_length()
    reloj = 2101*h//10000-1
    meta = Fraction(8539*h, 10000)
    beta = Fraction(94996, 100000)
    # Las dos cotas admiten cualquier X de la octava.
    minimo = Fraction(630928, 1000000)*(i+1+Fraction(12*h, 100))
    maximo = Fraction(63093, 100000)*(i+4+Fraction(12*h, 100))+1
    exigir(4*(minimo-84) >= 3*(i-84), h)
    exigir(200000*(maximo-84) <= 165013*(i-84), h)
    exigir(2011*k <= 5000*l and 2*l <= k, h)
    vuelta = k+L-6-Fraction(28*(h+1), 25)-Fraction(158497*l, 100000)
    volumen = Fraction(66887*(i-84)+97222*k, 100000)-2*H-4-meta
    pequenos = meta-2-H-beta*L
    altos = 112*h//100+85390*h//100000-2*L-2
    lentos = meta+reloj-beta*W-H-6
    pruebas = [vuelta, volumen, pequenos, altos, lentos]
    pasa = min(pruebas) > 0 and reloj > 2*H+6 and W <= 2*h
    if h >= 2**23:
        exigir(pasa and 2**23*H <= 24*h, (h, pruebas))
    print("h", h, "i", i, "k", k, "l", l, "L", L, "W", W, "H", H,
          "márgenes en bits", *pruebas, "pasa", pasa)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if min(args.anchos) < 1024:
        parser.error("Usar anchos de al menos 1024")
    comparar()
    for h in args.anchos:
        margenes(h)


if __name__ == "__main__":
    main()
