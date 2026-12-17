"""Cotejo de las hipótesis numéricas y del ensamblaje de palabras."""
import argparse
from fractions import Fraction

from control_margenes_caida import techo
from control_regreso_rapido import equilibrada, reconstruir
from control_regreso_total import exigir, paso
from control_doble_balota import vale, formula
from red_finita import indice_exterior


def margenes(h):
    i = 39*h//100
    k = h-i-3
    l = techo(Fraction(80441*k, 200000))
    L = 89887*h//100000
    W = techo(Fraction(28*(h+1), 25))+3
    H = h.bit_length()
    e = 2101*h//10000-1
    B = Fraction(8539*h, 10000)
    beta = Fraction(94996, 100000)
    minimo = Fraction(630928, 1000000)*(i+1+Fraction(12*h, 100))
    maximo = Fraction(665, 1054)*(i+3+Fraction(12*(h+1), 100))+1
    pruebas = [
        39*(minimo-16)+7-32*(i-16),
        Fraction(13201, 16000)*(i-16)-(maximo-16),
        k+L-6-Fraction(28*(h+1), 25)-Fraction(158497*l, 100000),
        Fraction(668875*(i-16)+972225*k, 1000000)-2*H-6-B,
        B-2-H-beta*L,
        112*h//100+85390*h//100000-2*L-2,
        B+e-beta*W-H-6]
    pasa = min(pruebas) > 0 and 2*l <= k and e > 2*H+6 and W <= 2*h
    if h >= 2**22:
        exigir(pasa and 2**22*H <= 23*h, (h, pruebas))
    print("h", h, "i", i, "k", k, "l", l, "márgenes", *pruebas, "pasa", pasa)


def trayectorias(h, cantidad):
    X = 1 << h
    M = 1 << (h+3*h//25)
    i = 39*h//100
    r = 0
    while X*3**r < 8*2**i*M:
        r += 1
    n, w = i-16, r-16
    k = h-i-3
    l = techo(Fraction(80441*k, 200000))
    Y = techo(Fraction(64*M*3**l, 2**k))-1
    exigir(Y < X and 32*n <= 39*w+7 and 0 < w < n, (h, n, w))
    exigir(8*2**i*M <= X*3**r <= 24*2**i*M, h)
    exigir(formula(n, w) > 0, n)
    marcas = {}
    for u in range(cantidad):
        centro = equilibrada(n, w, u*n//cantidad)
        if not vale(centro) or not vale(reversed(centro)):
            continue
        cola = equilibrada(k, l, u*k//cantidad)
        bits = [1]*4+centro+[1]*12+[0, 1]+cola
        x = reconstruir(bits)
        exigir(X//2 <= x < X and x % 16 == 15, (h, u))
        y = x
        for j, bit in enumerate(bits):
            exigir(y % 2 == bit, (h, u, j))
            if j <= i:
                z = indice_exterior(M, y)
                exigir((z is not None) == (j == i), (h, u, j))
            if j == i:
                exigir(y == 36*z+26 and 2*M < y < 48*M, (h, u))
            if j == i+2:
                exigir(y == 27*z+20 and M < y < 37*M, (h, u))
            y = paso(y)
        exigir(y <= Y and marcas.setdefault(z, x) == x, (h, u))
    exigir(len(marcas) > 1, h)
    print("trayectorias h", h, "n", n, "w", w, "k", k, "l", l,
          "marcas distintas con regreso", len(marcas))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", nargs="+", type=int, required=True)
    parser.add_argument("--trayectorias", nargs="+", type=int, required=True)
    parser.add_argument("--centros", type=int, required=True)
    args = parser.parse_args()
    if min(args.anchos) < 1024 or min(args.trayectorias) < 256 or args.centros < 8:
        parser.error("Usar anchos desde 1024, trayectorias desde 256 y al menos ocho centros")
    exigir(2**10702*13201**13201*2799**2799 < 16000**16000, "ascenso")
    exigir(2**194445*80441**80441*119559**119559 < 200000**200000, "regreso")
    for h in args.anchos:
        margenes(h)
    for h in args.trayectorias:
        trayectorias(h, args.centros)


if __name__ == "__main__":
    main()
