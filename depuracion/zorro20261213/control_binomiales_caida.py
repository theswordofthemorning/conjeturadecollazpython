"""Moda con pesos enteros y margen para el producto de dos binomiales."""
import argparse
from math import comb
from control_regreso_total import exigir


def tabla(n, a, b):
    s = a+b
    m = (n+1)*a//s
    masas = [comb(n, w)*a**w*b**(n-w) for w in range(n+1)]
    exigir(sum(masas) == s**n and masas[m] == max(masas), (n, a, b, m))
    potencia = a**a*b**b
    t = ((s**s-1)//potencia).bit_length()-1
    E = t*(n+1)//s
    for w in range((n+1)//2, n*a//s+1):
        exigir(comb(n, w) >= comb(n, m), (n, m, w))
        exigir(2**E*b <= s*(n+1)*comb(n, w), (n, w))
    return 1


def margen(h):
    i = 39*h//100
    n = i-16
    k = h-3-i
    H = h.bit_length()
    E = (8539*h+9999)//10000
    a = 10702*(n+1)//16000
    b = 194445*(k+1)//200000
    extra = a+b-2*H-10-E
    if h >= 2**22:
        exigir(extra >= 0, (h, extra))
    print("h", h, "exponentes de los dos bloques", a, b, "reserva en bits", extra)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--parametro", type=int, required=True)
    parser.add_argument("--anchos", nargs="+", type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 0 or args.parametro < 1 or min(args.anchos) < 64:
        parser.error("Se requiere largo no negativo, parámetro positivo y anchos desde 64")
    total = sum(tabla(n, a, b) for n in range(args.hasta+1)
                for a in range(1, args.parametro+1) for b in range(1, a+1))
    print("tablas completas", total)
    for h in args.anchos:
        margen(h)


if __name__ == "__main__":
    main()
