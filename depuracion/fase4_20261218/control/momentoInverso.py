"""Segundo momento del aditivo de sufijos, leyendo la inversión."""
from argparse import ArgumentParser
from csv import writer
from pathlib import Path


def filas(m, h, e, fin):
    tres = [1]
    while tres[-1] < 2**m:
        tres.append(3*tres[-1])
    s = len(tres)-1
    estados = {0: (1, 0, 0)}
    lmax = m+fin-e
    resultados = {}
    for l in range(1, lmax+1):
        nuevo = {}
        for p, (n, suma, cuadrado) in estados.items():
            if p+lmax-l >= s:
                nuevo[p] = n, suma*2, cuadrado*4
        for p, (n, suma, cuadrado) in estados.items():
            if p+1+lmax-l < s or tres[p+1] > 2**(l+h+e):
                continue
            a = tres[p]
            uno = (n, 2*suma+a*n, 4*cuadrado+4*a*suma+a*a*n)
            if p+1 == s:
                resultados[l] = uno
            elif p+1 in nuevo:
                v, u, w = nuevo[p+1]
                nuevo[p+1] = v+n, u+uno[1], w+uno[2]
            else:
                nuevo[p+1] = uno
        estados = nuevo
    for j in range(-h, fin+1):
        l = m+j-e
        if l >= s:
            yield m, s, e, j, l, *resultados.get(l, (0, 0, 0))


def calcular(op):
    with op.salida.open('w', encoding='utf-8', newline='') as f:
        out = writer(f, lineterminator='\n')
        out.writerow('m s E j largo cantidad suma cuadrados'.split())
        for m in op.largos:
            for e in range(op.desplazamiento+1):
                out.writerows(filas(m, op.umbral, e, op.final))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--salida', type=Path, required=True)
    p.add_argument('--largos', type=int, nargs='+', required=True)
    for campo in ('desplazamiento', 'umbral', 'final'):
        p.add_argument('--'+campo, type=int, required=True)
    calcular(p.parse_args())
