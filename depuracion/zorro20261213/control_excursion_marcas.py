"""Márgenes por enteros y trayectorias desde una palabra con primera marca."""
import argparse
from math import comb

from control_caida_diadica import termino
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def redondear(u, v):
    return (u+v-1)//v


def parametros(h):
    i = 3*h//8
    a = (h-i-3)//5
    exponente = 25*(i+4)+3*(h+1)
    # Sólo el candidato inicial usa una aproximación racional de log₃ 2.
    r = exponente*63093//2500000
    objetivo = 1 << exponente
    valor = 3**(25*r)
    while valor < objetivo:
        valor *= 3**25
        r += 1
    while valor >= objetivo*3**25:
        valor //= 3**25
        r -= 1
    exigir(objetivo <= valor < objetivo*3**25, h)
    return i, r, a


def cota(h):
    i, r, a = parametros(h)
    d = i-54
    exigir(800*d <= 1000*(r-54) <= 833*d, (h, i, r))
    marcas = comb(d, r-54)*comb(5*a, 2*a)//(2*(i+1))
    previsto = redondear(893*h, 1000)
    l = max(previsto, (3**(r+2+2*a)).bit_length())
    if h >= 131072:
        exigir(l == previsto, h)
    # Redondear hacia arriba los dos sumandos de la pérdida.
    chicos = 2*(l+1)*2**redondear(19*l, 20)
    chicos += redondear(2*4**l, 2**(28*h//25))
    W = redondear(28*(h+1), 25)+3
    n = 2**(43*h//200-1)
    exigir(9*2**(W-3) <= 2*2**W and n+W+h < 2*n, h)
    D = 6*(W+1)*2**redondear(19*W, 20)
    borde = 3*W*W+W*(W+1)
    exigir(borde < n, h)
    lentos = D//(n-borde)
    quedan = marcas-chicos-lentos
    meta = 2**redondear(17*(h+1), 20)
    if h >= 131072:
        exigir(quedan > meta, h)
    print("h", h, "i", i, "r", r, "bits extra", l-previsto, "bits de marcas, pequeños, lentos, meta",
          marcas.bit_length(), chicos.bit_length(), lentos.bit_length(), meta.bit_length(),
          "margen en bits enteros", (quedan//meta).bit_length()-1 if quedan >= meta else "sin margen")


def regular(n, w):
    return [((i+1)*w)//n-(i*w)//n for i in range(n)]


def trayectoria(h, extremo):
    X = 2**(h+1)-1 if extremo else 2**h
    # Raíz entera del techo para la comprobación directa.
    objetivo = X**28
    M = 2**redondear(28*(h+1), 25)
    while True:
        m = (24*M+objetivo//M**24)//25
        if m >= M:
            break
        M = m
    exigir(M**25 <= objetivo < (M+1)**25, h)
    i, r, a = parametros(h)
    inicio = [1]*21+regular(i-54, r-54)+[1]*21
    resto = regular(5*a, 2*a)+[0]*(h-i-3-5*a)
    bits = inicio+[1]*12+[0, 1]+resto
    v, w = termino(bits)
    exigir(len(bits) == h-1 and w == r+1+2*a, h)
    N = 2**(h-1)
    x = N+(-v*pow(3, -w, N)) % N
    y = x
    marca = None
    for j, bit in enumerate(bits):
        exigir(y % 2 == bit, (h, j))
        if j < i-12:
            exigir(y <= M, j)
        n = indice_exterior(M, y)
        if n is not None and marca is None:
            exigir(j == i and y == 36*n+26 and y >= 4*M, (h, j))
            marca = n
        if j == i+2:
            exigir(y == 27*marca+20, h)
        y = paso(y)
    exigir(marca is not None and y < 3**(r+2+2*a), h)
    exceso = max(0, y.bit_length()-redondear(893*h, 1000))
    if h >= 131072:
        exigir(exceso == 0, h)
    print("trayectoria", h, "extremo superior", extremo, "fecha del evento", i,
          "bits del índice", marca.bit_length(), "bits al final", y.bit_length(), "extra", exceso)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    parser.add_argument("--trayectorias", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if min(args.anchos+args.trayectorias) < 1024:
        parser.error("Usar anchos desde 1024 para estos controles")
    for h in args.trayectorias:
        for extremo in (False, True):
            trayectoria(h, extremo)
    for h in args.anchos:
        cota(h)


if __name__ == "__main__":
    main()
