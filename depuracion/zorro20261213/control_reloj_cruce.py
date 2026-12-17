"""Ventanas de cruce de ganancia por cilindros y por unión de los hijos."""
import argparse
from fractions import Fraction
from functools import lru_cache
from itertools import product

from control_regreso_total import exigir


@lru_cache(None)
def ramas(h, l, umbral):
    if h == 0:
        return bytes([int(l == 0 and 1 > umbral)])
    e = ramas(h-1, max(0, l-1), 2*umbral)
    o = ramas(h-1, max(0, l-1), 2*umbral/3)
    N = 3**(h-1)
    ambas = solo = 0
    vacia = l == 0 and 1 > umbral
    salida = bytearray(3*N)
    for z in range(3*N):
        a = e[2*z % N]
        b = o[(2*z-1)//3 % N] if z % 3 == 2 else 0
        ambas += a*b
        solo += vacia and a+b == 0
        salida[z] = vacia or a or b
    exigir(sum(salida)+ambas == 3*sum(e)+sum(o)+solo, (h, l, umbral))
    return bytes(salida)


def cilindros(h, umbral):
    N = 3**h
    primero = [h+1]*N
    ultimo = [-1]*N
    mayor = [Fraction(0)]*N
    fecha = [0]*N
    for j in range(h+1):
        for bits in product((0, 1), repeat=j):
            d = s = 0
            for i, bit in enumerate(bits, 1):
                if bit:
                    d += 3**s*2**(j-i)
                    s += 1
            modulo = 3**s
            base = (d*pow(2, -j, modulo)) % modulo
            g = Fraction(modulo, 2**j)
            for z in range(base, N, modulo):
                if g > mayor[z]:
                    mayor[z] = g
                    fecha[z] = j
                if g > umbral:
                    primero[z] = min(primero[z], j)
                    ultimo[z] = j
    return primero, fecha, ultimo


def controlar(h, umbral):
    primero, fecha, ultimo = cilindros(h, umbral)
    for l in range(h+1):
        exigir(ramas(h, l, umbral) == bytes(j >= l for j in ultimo), (h, l, umbral))
        corta = ramas(l, 0, umbral)
        exigir(corta*3**(h-l) == bytes(j <= l for j in primero), (h, l, umbral))
    visitan = [z for z, j in enumerate(ultimo) if j >= 0]
    exigir(all(primero[z] <= fecha[z] <= ultimo[z] for z in visitan), h)
    print("h", h, "D", umbral, "raíces", len(visitan), "en", 3**h,
          "sumas de fechas primera, máxima ganancia y última",
          *(sum(f[z] for z in visitan) for f in (primero, fecha, ultimo)))
    ramas.cache_clear()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", nargs="+", type=int, required=True)
    parser.add_argument("--umbrales", nargs="+", type=Fraction, required=True)
    args = parser.parse_args()
    if min(args.anchos) < 0 or min(args.umbrales) <= 0:
        parser.error("Usar anchos no negativos y umbrales positivos")
    for h in args.anchos:
        for umbral in args.umbrales:
            controlar(h, umbral)


if __name__ == "__main__":
    main()
