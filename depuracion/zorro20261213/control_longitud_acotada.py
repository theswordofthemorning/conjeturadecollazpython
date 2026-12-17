"""Contraste del peso total y de la contracción de 128 bloques."""
import argparse
from math import comb

from control_regreso_total import exigir, paso


def controlar(hasta, escalas):
    exigir(769**640*256 < 2**1024*256**640, "contracción")
    for a, q in ((0, 1), (17, 27), (13, 81)):
        for h in range(hasta+1):
            cuenta = [0]*(h+1)
            for i in range(2**h):
                x = a+q*i
                w = 0
                for _ in range(h):
                    w += x % 2
                    x = paso(x)
                cuenta[w] += 1
            exigir(cuenta == [comb(h, w) for w in range(h+1)], (a, q, h))
            total = sum(c*3**(h-w)*5**w for w, c in enumerate(cuenta))
            exigir(total == 8**h, (h, a, q, total))
        print("Progresión", a, q, "longitudes de 0 a", hasta, "suma final", total)
    for k in escalas:
        n = 256**k
        limite = 128*8**(8*k)//84375**k + 257*1024*k
        altas = sum(comb(8*k, w) for w in range(5*k+1, 8*k+1))
        exigir(altas*84375**k <= 8**(8*k), (k, altas))
        print("k", k, "bits de N y cota", n.bit_length(), limite.bit_length(),
              "cota < N", limite < n, "millonésimas de N", 10**6*limite//n)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--escalas", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if args.hasta < 0 or min(args.escalas) < 0:
        parser.error("Los parámetros deben ser no negativos")
    controlar(args.hasta, args.escalas)


if __name__ == "__main__":
    main()
