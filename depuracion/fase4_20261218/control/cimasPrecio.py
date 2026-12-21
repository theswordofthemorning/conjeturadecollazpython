"""Dos cálculos de todos los mínimos de llegada hasta agotar un presupuesto."""
from argparse import ArgumentParser
from csv import writer
from fractions import Fraction
from heapq import heappush, heappop
from pathlib import Path


def por_origen(tope, altura):
    candidatos = []
    seguro = 0
    # Un z<x tiene un inicio directo de coste z+1 menor que el actual.
    # Desde el sitio común los cocientes de costes son idénticos.
    for x in range(1, tope+1):
        z, j, w, den, escala, num = x, 0, 0, 1, 1, x+1
        vistos = set()
        while z >= x and num <= (tope+1)*den and z not in vistos:
            if z > seguro:
                candidatos.append((Fraction(num, den), x, j, w, z))
            if z >= altura:
                break
            vistos.add(z)
            if z % 2 == 0:
                z //= 2
                num += escala
            else:
                z = (3*z+1)//2
                w += 1
                den *= 3
                num *= 3
            escala *= 2
            j += 1
        if x % 2048 == 0:
            seguro = max(z for a, _, _, _, z in candidatos if a <= x+1)
            if seguro >= altura:
                break
    return sorted(candidatos)


def por_coste(tope, altura):
    # Los inicios se introducen uno a uno. La primera extracción
    # de cada sitio domina todos los futuros que pasen por él.
    vistos = set()
    cola = [(2, 1, 0, 0, 1)]
    while cola:
        a, x, j, w, z = heappop(cola)
        if j == 0 and x < tope:
            heappush(cola, (x+2, x+1, 0, 0, x+1))
        if z in vistos:
            continue
        vistos.add(z)
        yield (a, x, j, w, z)
        if z >= altura:
            break
        b = z & 1
        v = (3**b*z+b) >> 1
        numerador = (v+1) << (j+1)
        denominador = 3**(w+b)
        if v not in vistos and numerador <= (tope+1)*denominador:
            heappush(cola, (Fraction(numerador, denominador), x, j+1, w+b, v))


def intervalos(candidatos, altura):
    cima = 0
    for a, x, j, w, z in candidatos:
        if z > cima:
            yield cima+1, min(z, altura), x, j, w, z, a.numerator, a.denominator
            cima = z
            if z >= altura:
                break


def cruzar(op):
    if op.tope < 1 or op.altura < 1:
        raise ValueError('Faltan un presupuesto y una altura positivos')
    filas = list(intervalos(por_origen(op.tope, op.altura), op.altura))
    otros = list(intervalos(por_coste(op.tope, op.altura), op.altura))
    if filas != otros:
        raise ValueError('Diferencia entre orígenes y cola de prioridad')
    k, cambios, regresa, anterior = 1, 0, 0, 0
    for u, v, x, j, w, z, num, den in filas:
        if x != anterior:
            cambios += 1
            regresa += int(x < anterior)
        anterior = x
        if den*((z+1) << j) != num*3**w or j >= u or x > u:
            raise ValueError('Coste o primera fecha incompatibles')
        while 3**k-1 <= v:
            if not (u <= 3**k-1 and x < 2**k and 2**j < 3**w
                    and j >= k and num <= den*2**k):
                raise ValueError('Fuera de las cotas geométricas')
            k += 1
    print('Intervalos', len(filas), 'inicios', cambios, 'retrocesos', regresa,
          'último k', k-1, 'último tramo', filas[-1])
    with op.salida.open('w', newline='', encoding='utf-8') as f:
        csv = writer(f, lineterminator='\n')
        csv.writerow(('desde', 'hasta', 'x', 'j', 'w', 'Z', 'numerador', 'denominador'))
        csv.writerows(filas)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--tope', type=int, required=True)
    p.add_argument('--altura', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    cruzar(p.parse_args())
