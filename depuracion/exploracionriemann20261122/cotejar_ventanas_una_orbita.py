"""Comprueba los factores de ventanas móviles con órbitas positivas y todos los bits libres de un corte."""

import argparse
from collections import Counter
from math import gcd


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def ventana(xs):
    suma = impares = 0
    for i, x in enumerate(xs):
        if x % 2:
            suma = 3*suma + (1 << i)
            impares += 1
    delta = (1 << len(xs)) - 3**impares
    return impares, gcd(delta, suma), delta


def verificar(longitud, bits):
    periodo = 1 << longitud
    clases = [Counter() for _ in range(periodo)]
    con_factor = al_borde = ciclos = 0
    for m in range(1, (periodo << bits)+1):
        xs = [m]
        for _ in range(longitud+bits+1):
            xs.append(paso(xs[-1]))
        s, d, delta = ventana(xs[:longitud])
        diferencia = abs(xs[longitud]-m)
        assert gcd(delta, diferencia) == d
        k = (diferencia & -diferencia).bit_length()-1 if diferencia else None
        clases[m % periodo][bits if k is None else min(k, bits)] += 1
        if d == 1:
            continue
        con_factor += 1
        if k is None:
            ciclos += 1
        for j in range(1, min(bits+1, k+1 if k is not None else bits+1)+1):
            sj, dj, _ = ventana(xs[j:j+longitud])
            if k is not None and j == k+1:
                assert abs(sj-s) == 1 and gcd(d, dj) == 1
                al_borde += 1
            else:
                assert sj == s and dj == d
        if k is not None:
            assert diferencia % (d << k) == 0
    esperado = {k: 1 << (bits-k-1) for k in range(bits)}
    esperado[bits] = 1
    assert all(dict(c) == esperado for c in clases)
    print('L', longitud, 'clases', periodo, 'bits libres', bits, 'semillas con factor',
          con_factor, 'rupturas físicas cotejadas', al_borde, 'extremos iguales', ciclos)


if __name__ == '__main__':
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument('--longitud', type=int, required=True)
    opciones.add_argument('--bits', type=int, required=True)
    args = opciones.parse_args()
    if min(args.longitud, args.bits) < 1:
        opciones.error('Se necesitan longitud y bits positivos.')
    verificar(args.longitud, args.bits)
