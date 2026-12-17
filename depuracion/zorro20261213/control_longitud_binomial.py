"""Contrastar pesos reales, tramos y plazos binomiales con enteros."""
import argparse
from math import comb

from control_regreso_total import exigir, paso
from red_finita import cola_binomial, plazos, plazos_binomiales


def parametros(h):
    q = 0
    while 3**(q+1) <= 2**h:
        q += 1
    cola = sum((w+1-q)*comb(h, w) for w in range(q, h+1))
    exigir(cola_binomial(h, q) == cola, (h, q))
    return q, cola


def tramos(h):
    N = 2**h
    q, cola = parametros(h)
    cargos = mayor = origen = 0
    for x in range(N):
        y = x
        w = 0
        for _ in range(h):
            w += y % 2
            y = paso(y)
        cargos += max(0, w+1-q)
        if x == 0:
            continue
        vistos = set()
        y, impares = x, 0
        while y < N and y not in vistos:
            vistos.add(y)
            impares += y % 2
            y = paso(y)
        n = len(vistos)
        exigir(2**n*y <= 3**impares*x*N, (h, x, n, y))
        exigir(q*n <= h*impares+2*h*h, (h, x, n))
        exigir(n <= cola+3*h*h, (h, x, n, cola))
        if n > mayor:
            mayor, origen = n, x
    exigir(cargos == cola, (h, cargos, cola))
    print("h", h, "q", q, "cola", cola, "cota", cola+3*h*h,
          "longitud máxima", mayor, "primer origen", origen)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    parser.add_argument("--bordes", type=int, required=True)
    parser.add_argument("--techos", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if min(args.anchos) < 0 or args.bordes < 5 or min(args.techos) < 1:
        parser.error("Se requieren anchos no negativos, bordes ≥ 5 y techos positivos")
    for h in args.anchos:
        tramos(h)
    for h in range(5, args.bordes+1):
        corte = 2**(h+1)//9-1
        for M in (corte-1, corte, corte+1):
            i = h+(M > corte)
            q, cola = parametros(i)
            L = cola+3*i*i
            exigir(plazos_binomiales(M) == (L, L+i), (M, h, q))
    print("Bordes binomiales", 3*(args.bordes-4))
    for M in args.techos:
        print("M", M, "plazo por bloques", plazos(M)[1],
              "plazo binomial", plazos_binomiales(M)[1])


if __name__ == "__main__":
    main()
