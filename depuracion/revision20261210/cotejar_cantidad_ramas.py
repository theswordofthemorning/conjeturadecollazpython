"""Contrasta caminos inversos, clases ternarias y suma inclinada a un plazo finito."""
import argparse
from collections import Counter
from fractions import Fraction
from math import comb


def banda(maximo, umbral):
    if maximo <= umbral:
        return -1
    indice = 0
    while maximo > 2*umbral:
        indice += 1
        umbral *= 2
    return indice


def por_raiz(y, h, umbral):
    cantidades = Counter()
    ganancia_maxima = Fraction(1)
    reloj = 0
    pendientes = [(y,0,Fraction(1),Fraction(1))]
    while pendientes:
        raiz, j, ganancia, maximo = pendientes.pop()
        if ganancia > ganancia_maxima:
            ganancia_maxima, reloj = ganancia,j
        if ganancia > umbral:
            cantidades[banda(maximo,umbral)] += 1
        if j < h:
            par = ganancia/2
            pendientes.append((2*raiz,j+1,par,max(maximo,par)))
            if raiz%3 == 2:
                impar = 3*par
                pendientes.append(((2*raiz-1)//3,j+1,impar,max(maximo,impar)))
    return cantidades, (ganancia_maxima,reloj)


def por_palabras(h, umbral):
    modulo = 3**h
    cuentas = [Counter() for _ in range(modulo)]
    maximos = [(Fraction(1),0)]*modulo
    for j in range(h+1):
        for bits in range(2**j):
            numerador = s = 0
            maximo = ganancia = Fraction(1)
            for k in range(1,j+1):
                bit = (bits >> (k-1)) & 1
                numerador = 2*numerador + bit*3**s
                s += bit
                ganancia = Fraction(3**s,2**k)
                maximo = max(maximo,ganancia)
            potencia = 3**s
            resto = numerador*pow(2**j,-1,potencia) % potencia
            if ganancia <= min(umbral,1):
                continue
            fila = banda(maximo,umbral)
            for y in range(resto,modulo,potencia):
                if ganancia>umbral:
                    cuentas[y][fila] += 1
                if ganancia > maximos[y][0]:
                    maximos[y] = ganancia,j
    return cuentas,maximos


def cotejar(h, umbral):
    cuentas,maximos = por_palabras(h,umbral)
    for y,(cantidades,(ganancia,reloj)) in enumerate(zip(cuentas,maximos)):
        assert por_raiz(y,h,umbral) == (cantidades,(ganancia,reloj))
        if umbral >= 1 and ganancia > umbral:
            for m in range(1,reloj+2):
                if ganancia > umbral*Fraction(3,2)**(m-1):
                    assert cantidades.total() >= m
    media = Fraction(sum(c.total() for c in cuentas),3**h)
    por_pesos = sum(Fraction(comb(j,s),3**s) for j in range(h+1) for s in range(j+1)
                    if 3**s > umbral*2**j)
    assert media == por_pesos
    for alfa,p in [(1,Fraction(1,2)),(2,Fraction(3,4))]:
        inclinada = sum(comb(j,s)*p**s*(1-p)**(j-s)*(umbral*2**j/3**s)**alfa
                        for j in range(h+1) for s in range(j+1) if 3**s > umbral*2**j)
        assert inclinada == umbral**alfa*media
    segundo = Fraction(sum(c.total()**2 for c in cuentas),3**h)
    print(f'h={h}, K={umbral}, {3**h} raíces: media={media}, segundo momento truncado={segundo}, '
          f'máximo de conteo={max(c.total() for c in cuentas)}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--horizontes', type=int, nargs='+', required=True)
    ap.add_argument('--umbrales', type=Fraction, nargs='+', required=True)
    args = ap.parse_args()
    if min(args.horizontes)<0 or min(args.umbrales)<=0:
        ap.error('Use plazos no negativos y umbrales positivos.')
    for horizonte in args.horizontes:
        for umbral in args.umbrales:
            cotejar(horizonte,umbral)
