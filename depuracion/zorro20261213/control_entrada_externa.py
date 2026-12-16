"""Ganancia mayor que (3/2)^(t+1) sobre el prefijo de impares en 9k+2."""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd


def directas(m):
    # Palabra desde el visitante. Se calcula T^j(z)=(3^w z+c)/2^j.
    clases = set()
    for j in range(1, m+1):
        for bits in range(2**j):
            w = bits.bit_count()
            if 3**w * 2 <= 3*2**j:
                continue
            c = 0
            for i in range(j):
                if bits & (1 << i):
                    c = 3*c+2**i
            for t in range(j):
                if 3**w * 2**(t+1) <= 2**j * 3**(t+1):
                    break
                if t and bits >> (j-1):
                    break
                a = 2**j * 3**t * 9
                b = 2**j * (3**t * 3-2**t)-2**t*c
                d = gcd(a, 3**w)
                if b % d == 0:
                    modulo = 3**w//d
                    k = (-b//d * pow(a//d, -1, modulo)) % modulo
                    clases.add((modulo, k))
    return clases


def inversas(m):
    # Desde el destino, imponer cada paso impar restringiendo k a una
    # de las tres hijas. Se lleva el numerador con denominador fijo 2^t.
    clases = set()
    for t in range(m):
        den = 2**t
        objetivo = 3**(t+1)
        def visitar(j, a, b, modulo, k, g):
            if 2*g*den > objetivo*2**j:
                clases.add((modulo, k))
                return
            if j == m or 2*g*3**(m-j)*den <= objetivo*2**m:
                return
            visitar(j+1, 2*a, 2*b, modulo, k, g)
            if t and not j:
                return
            u, v = 2*a, 2*b-den
            if u % 3:
                r = -v*pow(u, -1, 3) % 3
                visitar(j+1, u, (u*r+v)//3, modulo*3, k+modulo*r, 3*g)
            elif not v % 3:
                visitar(j+1, u//3, v//3, modulo, k, 3*g)
        visitar(0, 9*3**t, 3**(t+1)-den, 1, 0, 1)
    return clases


def union(clases):
    vistas = set()
    for modulo, k in sorted(clases):
        potencia = 1
        while potencia < modulo and (potencia, k % potencia) not in vistas:
            potencia *= 3
        if potencia == modulo:
            vistas.add((modulo, k))
    return vistas


def fisico(m, clases):
    # Mismos restos, con un x positivo de m entradas impares por cada k.
    hallados = 0
    q = 3**m
    for k in range(q):
        t = (-(9*k+3)*pow(9*q, -1, 2**m)) % 2**m
        x = 9*(k+q*(t+2**(6*m+7)))+2
        assert (x+1) % 2**m == 0
        y = x
        destinos = {y}
        for _ in range(m):
            assert y % 2
            y = (3*y+1)//2
            destinos.add(y)
        minimo = min(destinos)
        for _ in range(m):
            destinos = {2*z for z in destinos} | {(2*z-1)//3 for z in destinos if z % 3 == 2}
            minimo = min(minimo, min(destinos))
        assert 3*minimo <= 2*x-1
        mejora = 3*minimo < 2*x-1
        assert mejora == any(k % modulo == r for modulo, r in clases)
        hallados += mejora
    print('Visitas físicas', m, hallados, q)


def comprobar(m, tope):
    adelante = union(directas(m))
    atras = union(inversas(m))
    assert adelante == atras
    fraccion = sum((Fraction(1, b) for b, k in atras), Fraction())
    cantidad = fraccion*3**m
    assert cantidad.denominator == 1 and fraccion <= Fraction(191, 200)
    print(m, len(atras), cantidad, 3**m, fraccion)
    if 1 <= m <= tope:
        fisico(m, atras)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--plazos', type=int, nargs='+', required=True)
    p.add_argument('--fisico', type=int, required=True)
    a = p.parse_args()
    if min(a.plazos) < 0 or not __debug__:
        p.error('Usar plazos no negativos y comprobaciones activas.')
    print('m clases_disjuntas descartados total fracción')
    for plazo in a.plazos:
        comprobar(plazo, a.fisico)
