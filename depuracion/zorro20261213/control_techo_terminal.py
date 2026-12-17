"""Componentes de todas las bajadas y visitas ordinarias a los puntos forzados."""
import argparse
from array import array

from control_regreso_total import exigir, paso


def representante(padre, x):
    while padre[x] != x:
        padre[x] = padre[padre[x]]
        x = padre[x]
    return x


def unir(padre, x, y):
    a = representante(padre, x)
    b = representante(padre, y)
    if a != b:
        padre[max(a, b)] = min(a, b)
        return 1
    return 0


def anadir(padre, a):
    uniones = 0
    if a % 3 == 2:
        uniones += unir(padre, a, (2*a-1)//3)
    if a % 2 == 0:
        return uniones+unir(padre, a, a//2), None
    if a % 4 == 1:
        uniones += unir(padre, a, (3*a+1)//4)
    x = a
    while x % 2:
        x = paso(x)
    if x % 4 == 0:
        uniones += unir(padre, a, a//2)
    if a % 3 != 2 and a % 4 == 3 and x % 4 == 2:
        exigir(x % 36 == 26, (a, x))
        return uniones, x//36
    return uniones, None


def corte(padre, terminales, componentes, M, visita):
    cerradas = {}
    for s, n in terminales:
        if 24*n+17 <= M:
            continue
        m = representante(padre, s)
        exigir(1 < m <= s and m not in cerradas, (M, m, s, n))
        cerradas[m] = s, n
    exigir(len(cerradas) == len(terminales)-(M+7)//24, M)
    exigir(componentes >= 1+len(cerradas), M)
    print("M", M, "terminales >1", len(terminales), "cerradas", len(cerradas),
          "componentes", componentes, "sin cerrada ni 1", componentes-1-len(cerradas))
    if visita:
        cantidad = maxima = 0
        for x in range(2, M+1):
            m = representante(padre, x)
            if m not in cerradas:
                continue
            _, n = cerradas[m]
            y, j = x, 0
            while y != 27*n+20:
                exigir(y != 1 and j < 10000, (M, x, n, y, j))
                y = paso(y)
                j += 1
            cantidad += 1
            maxima = max(maxima, j)
        print("visitas a 27n+20", cantidad, "máxima fecha", maxima)
    for C in (1, 2, 4, 8, 16, 32):
        N = M//C
        a = sum(s <= N for s, _ in cerradas.values())
        b = sum(m <= N for m in cerradas)
        exigir(a <= b, (M, C, a, b))
        print("C", C, "N", N, "fuentes", a, "mínimos en esas componentes bajo N", b)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techos", nargs="+", type=int, required=True)
    parser.add_argument("--visitas-hasta", type=int, required=True)
    args = parser.parse_args()
    if min(args.techos) < 2 or args.visitas_hasta < 0:
        parser.error("Se requieren techos ≥ 2 y visitas-hasta ≥ 0")
    padre = array("I", [0, 1])
    terminales = []
    componentes = 1
    for M in sorted(set(args.techos)):
        for a in range(len(padre), M+1):
            padre.append(a)
            uniones, n = anadir(padre, a)
            componentes += 1-uniones
            if n is not None:
                terminales.append((a, n))
        corte(padre, terminales, componentes, M, M <= args.visitas_hasta)


if __name__ == "__main__":
    main()
