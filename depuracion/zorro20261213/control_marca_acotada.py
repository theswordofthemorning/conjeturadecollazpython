"""Balotaje del regreso, palabras reconstruidas y altura de la marca."""
import argparse
from math import comb

from control_doble_balota import vale
from control_regreso_rapido import equilibrada, reconstruir
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def balota(k, a, b):
    buenos = [0]*(k+1)
    for i in range(1 << k):
        x = a+b*i
        l = 0
        for j in range(1, k+1):
            l += x % 2
            x = paso(x)
            if 2*l > j:
                break
        else:
            buenos[l] += 1
    for l, n in enumerate(buenos):
        total = comb(k, l)
        resta = 0 if not l else comb(k, l-1)
        exigir(n == max(0, total-resta), (k, a, b, l))
        if 7*l <= 3*(k+1):
            exigir(4*n >= total, (k, l))
    return sum(buenos)


def construir(h, cantidad):
    X = 1 << h
    M = 1 << (h+3*h//25)
    i = 39*h//100
    r = 0
    while 3**r*X < 8*2**i*M:
        r += 1
    n, w = i-16, r-16
    k = h-i-3
    l = (80441*k+199999)//200000
    Y = (64*M*3**l-1)//2**k
    exigir(32*n <= 39*w+7 and 0 < w < n and Y < X, h)
    cola = equilibrada(k, l, 0)
    peso = 0
    for j, bit in enumerate(cola, 1):
        peso += bit
        exigir(2*peso <= j, (h, j))
    marcas = {}
    admitidos = 0
    for u in range(cantidad):
        centro = equilibrada(n, w, u*n//cantidad)
        if not (vale(centro) and vale(reversed(centro))):
            continue
        palabra = [1]*4+centro+[1]*12+[0, 1]+cola
        x = reconstruir(palabra)
        exigir(X//2 <= x and x+9 <= X and x % 16 == 15, (h, u))
        orbita = [x]
        for bit in palabra:
            exigir(orbita[-1] % 2 == bit, (h, u))
            orbita.append(paso(orbita[-1]))
        y, z = orbita[i], orbita[i+2]
        a = y//36
        c = 24*a+17
        exigir(all(indice_exterior(M, t) is None for t in orbita[:i]), (h, u))
        exigir(indice_exterior(M, y) == a and y == 36*a+26, (h, u))
        exigir(2*M < y < 24*M and M < c < 16*M and z == 27*a+20, (h, u))
        exigir(max(orbita[i+3:]) < z and orbita[-1] <= Y, (h, u))
        exigir(all(indice_exterior(c, t) is None for t in orbita), (h, u))
        exigir(marcas.setdefault(a, x) == x, (h, u))
        admitidos += 1
    exigir(len(marcas) > 1, h)
    print("h", h, "k", k, "l", l, "centros admitidos", admitidos,
          "orígenes y marcas distintos", len(marcas))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--trayectorias", type=int, nargs="+", required=True)
    parser.add_argument("--centros", type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 0 or min(args.trayectorias) < 1024 or args.centros < 16:
        parser.error("Usar profundidad no negativa, anchos desde 1024 y al menos 16 centros")
    for k in range(args.hasta+1):
        totales = [balota(k, a, b) for a, b in [(0, 1), (13, 3), (29, 19)]]
        exigir(len(set(totales)) == 1, k)
        print("k", k, "palabras en cada progresión", totales[0])
    for h in args.trayectorias:
        construir(h, args.centros)


if __name__ == "__main__":
    main()
