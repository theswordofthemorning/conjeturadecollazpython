"""Separación de palabras densas, primera marca y extremo sin visitas."""
import argparse
from math import comb

from control_caida_diadica import termino
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def cortas(h):
    total = 0
    visitas = {}
    for x in range(1, 2**h+1):
        y = x
        r = 0
        densa = True
        for i in range(h+1):
            exigir((y+1) << i <= 3**i*(x+1), (x, i))
            densa &= 2*i <= 3*r
            if densa:
                exigir(3**r*x <= y << i < 3**r*(x+9), (x, i, r))
                llave = i, r, y, x % 16
                exigir(llave not in visitas, (llave, x))
                visitas[llave] = x
                total += 1
            r += y % 2
            y = paso(y)
    print("h", h, "prefijos densos distintos con su residuo", total)


def familia(h, k, cuantos):
    X = 2**h
    M = X << k
    i = h-3
    r = 0
    while 3**r < 1 << (i+3+k):
        r += 1
    d, l = i-84, r-84
    exigir(3*d <= 4*l < 4*d, (h, k, d, l))
    exigir(3**(3*h) < 2**(4*(k+h)) and 2**(h+k) < 3**h, (h, k))
    cilindros = set()
    indices = set()
    for u in range(cuantos):
        b = d*u//cuantos
        centro = [((j+1)*l+b)//d-(j*l+b)//d for j in range(d)]
        bloque = [1]*36+centro+[1]*36
        for lista in (bloque, bloque[::-1]):
            peso = 0
            for j, bit in enumerate(lista, 1):
                peso += bit
                exigir(2*j <= 3*peso, (h, k, u, j))
        bits = bloque+[1]*12+[0, 1]
        v, w = termino(bits)
        N = X//2
        x = N+(-v*pow(3, -w, N)) % N
        exigir(x % 16 == 15 and w == r+1, (h, k, x))
        if x in cilindros:
            continue
        cilindros.add(x)
        y = x
        marca = None
        for j, bit in enumerate(bits):
            exigir(bit == y % 2, (h, k, j))
            n = indice_exterior(M, y)
            if j < i:
                exigir(n is None, (h, k, j))
            elif j == i:
                exigir(n is not None and 2*M < y < 48*M, (h, k, j))
                exigir(y == 36*n+26 and 3**r*x <= y << i < 3**r*(x+9), (h, k, j))
                marca = n
            y = paso(y)
        exigir(y == 27*marca+20 and marca not in indices, (h, k))
        indices.add(marca)
    print("h", h, "K=2^", k, "peso", r, "bits de la cota combinatoria",
          (comb(d, l)//2).bit_length(), "trayectorias y marcas distintas", len(indices))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cortas", nargs="+", type=int, required=True)
    parser.add_argument("--anchos", nargs="+", type=int, required=True)
    parser.add_argument("--porcentajes", nargs="+", type=int, required=True)
    parser.add_argument("--centros", type=int, required=True)
    args = parser.parse_args()
    if min(args.cortas) < 0 or min(args.anchos) < 128 or args.centros <= 0:
        parser.error("Se requieren longitudes no negativas, anchos desde 128 y centros positivos")
    for h in args.cortas:
        cortas(h)
    for h in args.anchos:
        for p in args.porcentajes:
            familia(h, h*p//100, args.centros)


if __name__ == "__main__":
    main()
