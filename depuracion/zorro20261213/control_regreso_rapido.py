"""Dos pesos necesarios, franja de ocho pasos y separación de marcas."""
import argparse
from math import comb, isqrt

from control_caida_diadica import termino
from control_regreso_total import exigir, paso
from control_ventana_marcas import exterior
from red_finita import indice_exterior


def comparar(h, a, b):
    X, M, Y = 2**h, 2**(h+a), 2**b
    cota = 0
    for j in range(2, h):
        uno = sum(comb(j, r) for r in range(j+1) if M*2**j < 2*X*3**r)
        for k in range(1, h-j+1):
            dos = sum(comb(k, l) for l in range(k+1) if M*3**l <= Y*2**k)
            cota += uno*dos*2**(h-j-k)
    marcas = set()
    casos = 0
    for x in range(1, X+1):
        y, z, r, l = x, None, 0, 0
        for t in range(1, h+1):
            if z is None:
                r += y % 2
            else:
                l += y % 2
            y = paso(y)
            if z is None:
                if t >= 2 and exterior(y, M):
                    j, z = t, y
            elif y <= Y:
                exigir(M*2**j < 2*X*3**r and M*3**l <= Y*2**(t-j), (x, z, t))
                casos += 1
                marcas.add(z)
                break
    exigir(len(marcas) <= casos <= cota, (X, M, Y))
    print("h", h, "log₂ M", h+a, "log₂ Y", b, "marcas", len(marcas),
          "orígenes", casos, "cota de palabras", cota)


def pesos(i, k, X, M, Y):
    r, l = 0, 0
    while X*3**r < 8*M*2**i:
        r += 1
    while 64*M*3**(l+1) <= Y*2**k:
        l += 1
    exigir(8*M*2**i <= X*3**r < 24*M*2**i, i)
    exigir(64*M*3**l <= Y*2**k < 192*M*3**l, k)
    exigir(3*(i-84) <= 4*(r-84) < 4*(i-84) and 0 < 2*l < k-8, (i, k, r, l))
    return r, l


def equilibrada(n, w, b):
    return [((j+1)*w+b)//n-(j*w+b)//n for j in range(n)]


def reconstruir(bits):
    v, w = termino(bits)
    N = 1 << len(bits)
    return N+(-v*pow(3, -w, N)) % N


def construir(h, a, b, t, cantidad):
    X, M, Y = 2**h, 2**(h+a), 2**b
    antes = h*t//1000
    radio = isqrt(h)
    cortes = range(antes-radio, antes+radio+1, 8)
    marcas = {}
    origenes = set()
    franjas = set()
    cota = 0
    for i in cortes:
        k = h-3-i
        r, l = pesos(i, k, X, M, Y)
        centros = comb(i-84, r-84)
        balotas = comb(k-8, l)-comb(k-8, l-1)
        cota += centros*balotas
        cola = equilibrada(k-8, l, 0)[::-1]+[0]*8
        for u in range(cantidad):
            centro = equilibrada(i-84, r-84, u*(i-84)//cantidad)
            bloque = [1]*36+centro+[1]*36
            for lista in (bloque, bloque[::-1]):
                peso = 0
                for j, bit in enumerate(lista, 1):
                    peso += bit
                    exigir(3*peso >= 2*j, (i, j))
            bits = bloque+[1]*12+[0, 1]+cola
            x = reconstruir(bits)
            if x in origenes:
                continue
            origenes.add(x)
            y, n, regreso = x, None, k+1
            for j, bit in enumerate(bits):
                exigir(y % 2 == bit, (i, j, x))
                if j <= i:
                    n = indice_exterior(M, y)
                    exigir((n is not None) == (j == i), (i, j))
                if j == i+2:
                    exigir(y == 27*n+20 and M < y < 37*M, (i, n))
                y = paso(y)
                if j >= i+2 and y <= Y:
                    regreso = min(regreso, j-i-1)
            exigir(k-8 < regreso <= k and y <= Y, (i, k, regreso))
            exigir(n not in marcas, (n, i))
            marcas[n] = x
            franjas.add(regreso-k)
    exigir(len(origenes) == len(marcas) <= (cota+1)//2, h)
    print("h", h, "log₂ M", h+a, "log₂ Y", b, "cortes", len(cortes),
          "marcas distintas", len(marcas), "R-k observados", *sorted(franjas),
          "bits de cota inferior", ((cota+1)//2).bit_length())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cortas", type=int, nargs="+", required=True)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    parser.add_argument("--milesimas", type=int, nargs=3, required=True)
    parser.add_argument("--centros", type=int, required=True)
    args = parser.parse_args()
    a, b, t = args.milesimas
    if (min(args.cortas) < 1 or min(args.anchos) < 1024 or args.centros < 1
            or not (a > 0 and 0 < b <= 1000 and 0 < t < 1000)):
        parser.error("Revise anchos, centros y milésimas de λ, q y t")
    for h in args.cortas:
        comparar(h, h*a//1000, h*b//1000)
    for h in args.anchos:
        construir(h, h*a//1000, h*b//1000, t, args.centros)


if __name__ == "__main__":
    main()
