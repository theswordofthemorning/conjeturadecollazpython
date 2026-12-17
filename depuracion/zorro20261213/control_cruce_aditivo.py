"""Doble umbral en palabras, trayectorias y árboles con pesos enteros."""
import argparse
from itertools import product

from control_regreso_total import exigir, paso


def cola(h, a, b):
    if not a:
        return 4**h
    if not h or a >= b*2**h:
        return 0
    return cola(h-1, a, 2*b)+3*cola(h-1, max(0, 3*a-b), 2*b)


def arbol(h, u, v, a, b):
    if u <= v and not a:
        return 2**h
    if not h or a >= b*2**h or u*2**h > v*3**h:
        return 0
    return (arbol(h-1, 2*u, v, a, 2*b)
            + arbol(h-1, 2*u, 3*v, max(0, 3*a-b), 2*b))


def palabras(h, u, v, a, b):
    peso = cruces = 0
    for bits in product(range(2), repeat=h):
        dos = tres = 1
        resto = 0
        cruza = u <= v and not a
        for bit in bits:
            if bit:
                tres *= 3
                resto = 3*resto+dos
            dos *= 2
            cruza |= u*dos <= v*tres and a*tres <= b*resto
        cruces += cruza
        if a*tres <= b*resto:
            peso += tres
    return peso, cruces


def orbita(x, h, u, v, a, b):
    y = x
    tres = 1
    for i in range(h+1):
        if u*2**i <= v*tres and (b*x+a)*tres <= b*2**i*y:
            return True
        if y % 2:
            tres *= 3
        y = paso(y)
    return False


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--arbol", type=int, required=True)
    args = parser.parse_args()
    if not 0 <= args.hasta <= args.arbol:
        parser.error("Se requiere 0 ≤ hasta ≤ arbol")
    pruebas = [(1, 1, 0, 1), (1, 1, 1, 3), (1, 2, 2, 3),
               (3, 2, 0, 1), (5, 3, 12, 7), (2, 1, 3, 1),
               (1, 4, 47, 9), (7, 1, 8, 1), (19, 3, 31, 1)]
    bloques = [(0, 1), (1, 3), (37, 17)]
    print("h, suma de pesos y suma de conteos sobre", len(pruebas), "umbrales")
    for h in range(args.arbol+1):
        pesos = cruces = 0
        for u, v, a, b in pruebas:
            w = cola(h, a, b)
            c = arbol(h, u, v, a, b)
            exigir((a+b)*w <= 4*b*4**h and u*2**h*c <= v*w, (h, u, v, a, b))
            if h <= args.hasta:
                exigir((w, c) == palabras(h, u, v, a, b), (h, u, v, a, b))
                for d, q in bloques:
                    suma = sum(orbita(d+q*i, h, u, v, a, b) for i in range(2**h))
                    exigir(suma == c, (d, q, h, u, v, a, b, suma, c))
            pesos += w
            cruces += c
        print(h, pesos, cruces)


if __name__ == "__main__":
    main()
