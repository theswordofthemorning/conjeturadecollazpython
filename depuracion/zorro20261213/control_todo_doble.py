"""Contraste entero de las elecciones de la octava y del plazo."""
import argparse

from control_regreso_total import exigir


def techo(x):
    objetivo = x**28
    bajo, alto = x, 1 << ((objetivo.bit_length()+24)//25)
    while alto-bajo > 1:
        medio = (bajo+alto)//2
        if medio**25 <= objetivo:
            bajo = medio
        else:
            alto = medio
    exigir(bajo**25 <= objetivo < (bajo+1)**25, x.bit_length())
    return bajo


def revisar(h, caso):
    i = 39*h//100
    k = h-i-3
    l = (80441*k+199999)//200000
    nivel = 89887*h//100000
    ancho = (28*(h+1)+24)//25+3
    plazo = 2101*h//10000
    exponente = (8539*h+9999)//10000
    if caso == "potencia":
        exigir(h % 25 == 0, h)
        # Para X=2^h cancelar X antes de multiplicar.
        corte = 1 << (i+3+3*h//25)
        m = 1 << (28*h//25)
        factor = 1
    else:
        x = {"inferior": 1 << h, "medio": 3 << (h-1), "superior": (2 << h)-1}[caso]
        m = techo(x)
        corte = m << (i+3)
        factor = x
    exigir(1 << (28*h//25) <= m and 9*(m+1) <= 2 << ancho, (h, caso))
    # La semilla sólo acorta la búsqueda. Ambas caras se verifican con enteros.
    r = (corte.bit_length()-factor.bit_length())*63093//100000
    valor = 3**r*factor
    while valor < corte:
        valor *= 3
        r += 1
    while valor >= 3*corte:
        valor //= 3
        r -= 1
    exigir(valor//3 < corte <= valor < 3*corte, (h, caso))
    exigir(630928*(100*i+100+12*h) <= 100000000*r, h)
    exigir(105400*r <= 665*(100*i+312+12*h)+105400, h)
    n, w = i-16, r-16
    regreso = (3**l*m) << 6
    margen = k+nivel-(regreso-1).bit_length()
    exigir(8539*(h+1) <= 10000*(exponente+1) and 10000*plazo <= 2101*h, h)
    if h >= 2**22:
        exigir(32*n <= 39*w+7 and 16000*w <= 13201*n and 2*l <= k, h)
        exigir(margen >= 0 and ancho+2+k <= 1 << (plazo-1), h)
    print("h", h, caso, "r", r, "l", l, "margen de regreso", margen,
          "exponentes de cantidad y plazo", exponente+1, plazo)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--octavas", type=int, nargs="+", required=True)
    parser.add_argument("--potencias", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if min(args.octavas+args.potencias) < 64 or any(h % 25 for h in args.potencias):
        parser.error("Usar anchos desde 64 y múltiplos de 25 para las potencias")
    for h in args.octavas:
        for caso in ("inferior", "medio", "superior"):
            revisar(h, caso)
    for h in args.potencias:
        revisar(h, "potencia")


if __name__ == "__main__":
    main()
