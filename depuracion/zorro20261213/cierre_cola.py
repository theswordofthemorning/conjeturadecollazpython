"""Paso por una clase final para todos los inicios. Dos controles finitos."""
import argparse
from collections import Counter
from control_regreso_total import exigir, paso


def final(x, j):
    for _ in range(j):
        x = paso(x)
    return x


def buenos(t):
    # Levantar cada residuo bajo por la pendiente de su palabra.
    bajos = 2**t
    salida = set()
    for a in range(bajos):
        x, w = a, 0
        for _ in range(t):
            w += x % 2
            x = paso(x)
        b = (11-x)*pow(3**w, -1, 16) % 16
        salida.add(a+b*bajos)
    return salida


def cruce(k, c, directo):
    t = k+c
    m = 2**(t+4)
    n = 2**k
    g = buenos(t)
    exigir(len(g) == 2**t, (k, c))
    if directo:
        exigir({a for a in range(m) if final(a, t) % 16 == 11} == g, t)
        # Se suman las incidencias para cada (inicio, paso).
        for j in range(k):
            parejas = Counter((a-b) % m for a in g for b in g)
            suma = sum(parejas[(2**j*d) % m] for d in range(m))
            exigir(suma*256 == m*m, (k, c, j))
    todo = (1 << m)-1
    mascara = sum(1 << x for x in g)
    d = 1
    malas = []
    primero = None
    for w in range(m//4):
        cubiertos = mascara
        for j in range(k):
            salto = d*2**j % m
            cubiertos |= ((cubiertos >> salto) | (cubiertos << (m-salto))) & todo
        if cubiertos != todo:
            malas.append(w)
        elif primero is None:
            primero = w
        d = 3*d % m
        exigir((d == 1) == (w+1 == m//4), w)
    if primero is not None and directo:
        d = pow(3, primero, m)
        exigir(all(any((b+j*d) % m in g for j in range(n)) for b in range(m)), (k,c))
    exigir(len(malas)*n*n <= 60*m*m, (k, c))
    print('cierre', k, c, m//4, len(malas), primero, flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--bits', nargs='+', type=int, required=True)
    parser.add_argument('--excesos', nargs='+', type=int, required=True)
    args = parser.parse_args()
    exigir(min(args.bits) >= 1 and min(args.excesos) >= 0, args)
    for c in args.excesos:
        for k in args.bits:
            cruce(k, c, k+c <= 8)
