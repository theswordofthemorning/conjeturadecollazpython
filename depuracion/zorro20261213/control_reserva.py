"""Cota para la densidad límite mediante el primer cruce de una rama inversa."""
from argparse import ArgumentParser
from array import array
from fractions import Fraction
from math import ceil


ESCALA = 10**24


def por_pares(w):
    # Contraste independiente por bloques de dos pasos del atajo.
    s = 0
    while w != 1:
        r = w % 4
        if r == 0:
            w //= 4
            s -= 2
        elif r == 1:
            w = (3*w+1)//4
        elif r == 2:
            w = (3*w+2)//4
        else:
            w = (9*w+5)//4
            s += 2
        if w == 2:
            return s-1
    return s


def cota(hasta, contraste):
    # Cada vuelta por 1,2 añade un impar y un par. El exceso se conserva.
    excesos = array('h', [0])*(hasta+1)
    suma = casos = maximo = controles = 0
    minimo = None
    for w in range(2, hasta+1):
        x = w
        p = 0
        while x >= w:
            if x % 2:
                x = (3*x+1)//2
                p += 1
            else:
                x //= 2
                p -= 1
        e = excesos[x]+p
        excesos[w] = e
        d = e-2
        activo = (d >= 34 and (w+(1 if d % 2 == 0 else 2)) % 3 == 2
                  and w*2**(d+1) <= 3**(d+1))
        if activo or w <= contraste or w % 100003 == 0 or w == hasta:
            assert e == por_pares(w)
            controles += 1
        if not activo:
            continue
        if minimo is None:
            minimo = w
        maximo = max(maximo, d)
        casos += 1
        den = (4*w+13)**2
        suma += (1089*ESCALA+den-1)//den
    base = Fraction(5, 3**30)
    interior = Fraction(suma, ESCALA)
    exterior = Fraction(2178, 144*(hasta//3))
    total = base+interior+exterior
    print('Hasta w', hasta, 'contrastes a dos pasos', controles)
    print('Admitidos, menor w y mayor d', casos, minimo, maximo)
    print('Base hasta d=33', base)
    print('Parte interior redondeada hacia arriba a escala', ESCALA, suma)
    print('Cota exterior', exterior)
    print('Cota total', total)
    print('Por mil millones, a lo sumo', ceil(total*10**9))


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--hasta', type=int, required=True)
    opciones.add_argument('--contraste', type=int, required=True)
    args = opciones.parse_args()
    if args.hasta % 3 or not 2 <= args.contraste <= args.hasta:
        opciones.error('Se requiere un múltiplo de tres como tope y 2 ≤ contraste ≤ tope')
    cota(args.hasta, args.contraste)
