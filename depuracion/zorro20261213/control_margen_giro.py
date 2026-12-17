"""Acotar el error en todos los cortes X para cada precio máximo Y especificado."""
import argparse
from fractions import Fraction as Q
from math import lcm

from control_emparejar_fuente import parejas
from control_regreso_total import exigir
from giros_mitad import parcial, intervalo


def contraste(y, perdidos):
    # R(y,x) cuenta m>x con precio c≤y y c<2m. Su predicción es decreciente.
    # Entre dos escalones basta cotejar los dos extremos enteros.
    h = y.bit_length()
    masas, pendiente = parcial(h)
    terminos = [(y*p/24, q*p/24) for q, p in masas.items()]
    d = lcm(*(t.denominator for par in terminos for t in par))
    datos = [(int(d*a), int(d*b)) for a, b in terminos]
    error = 0
    for i, m in enumerate(sorted(perdidos)):
        for x, r in ((m-1, len(perdidos)-i), (m, len(perdidos)-i-1)):
            s = sum(max(0, a-b*x) for a, b in datos)
            error = max(error, abs(d*r-s))
    error = max(error, abs(d*len(perdidos)-sum(a for a, _ in datos)))
    margen = Q(error, d)+y*pendiente/24
    exigir(margen <= 12*h**3, (y, margen))
    print('Y', y, 'pérdidas', len(perdidos), 'error uniforme a lo sumo',
          -(-1000*margen//1), 'milésimas')


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--techos', type=int, nargs='+', required=True)
    p.add_argument('--pasos', type=int, required=True)
    a = p.parse_args()
    techos = sorted(set(a.techos))
    exigir(techos[0] >= 2 and a.pasos > 0, vars(a))
    ultimos = [(t-17)//24 for t in techos]
    perdidos = []
    j = 0
    while j < len(techos) and ultimos[j] < 0:
        contraste(techos[j], perdidos)
        j += 1
    for n, u, v in parejas(ultimos[-1]):
        m = max(u, v)
        if u != v and 24*n+17 < 2*m:
            perdidos.append(m)
        while j < len(techos) and ultimos[j] == n:
            contraste(techos[j], perdidos)
            j += 1
    exigir(j == len(techos), j)
    masas, e = parcial(a.pasos)
    media = sum((2-q)*p for q, p in masas.items())/24
    print('f(2) en unidades de 10^(-30)', intervalo(media, e/24, 30))


if __name__ == '__main__':
    main()
