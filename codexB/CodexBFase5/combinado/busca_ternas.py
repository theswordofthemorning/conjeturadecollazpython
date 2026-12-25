"""Búsqueda heurística de tres entradas equiespaciadas con un destino común.

Las paridades de las otras dos entradas se deducen de la primera.
Solo se guarda una palabra por estado. Las podas y los topes sirven
para descubrir testigos, no para probar ausencias.
"""

import argparse


def reconstruir(palabra, h):
    extra, factor = 0, 1
    for i in range(h):
        if (palabra >> i) & 1:
            extra = 3*extra+(1 << i)
            factor *= 3
    c = -extra*pow(factor, -1, 1 << h) % (1 << h)
    return c, (c*factor+extra) >> h


def buscar(salto, largo, capacidad, diferencia, hasta, primero):
    pot = [3**i for i in range(largo+1)]
    estados = {(salto, 2*salto, 0, 0, 0): 0}
    for i in range(1, hasta+1):
        umbral = 0
        while 3*pot[umbral] <= 2**(i+1):
            umbral += 1
        nuevos = {}
        for (d, e, a, b, c), palabra in estados.items():
            m, n = max(a, b), max(a, c)
            for u in (primero, 1-primero):
                v, w = (d+u)%2, (e+u)%2
                A, B, C = a+u, b+v, c+w
                if min(A, B, C) < umbral:
                    continue
                M, N = max(A, B), max(A, C)
                D = (d*pot[M-m]+v*pot[M-B]-u*pot[M-A])//2
                E = (e*pot[N-n]+w*pot[N-C]-u*pot[N-A])//2
                bits = palabra+(u << (i-1))
                if D == E == 0 and A == B == C:
                    yield i, A, *reconstruir(bits, i)
                    continue
                if abs(D)*2**(i+1) > (largo-i)*pot[M] or abs(E)*2**(i+1) > (largo-i)*pot[N]:
                    continue
                if max(A, B, C)-min(A, B, C) <= min(diferencia, largo-i):
                    nuevos[D, E, A, B, C] = bits
        if len(nuevos) > capacidad:
            raise ValueError(("tope de estados", i, len(nuevos)))
        estados = nuevos


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for campo in ("salto", "largo", "capacidad", "diferencia", "hasta", "primero"):
        p.add_argument("--"+campo, type=int, required=True)
    args = p.parse_args()
    if args.primero not in (0, 1) or not 0 < args.hasta <= args.largo or args.salto < 1:
        p.error("usar primero 0 o 1, 1 <= hasta <= largo y salto positivo")
    for candidato in buscar(**vars(args)):
        print(*candidato)
