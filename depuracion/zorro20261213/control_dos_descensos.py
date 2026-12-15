"""Selección exterior exacta y cotas del descenso simultáneo."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import ceil, floor, isqrt

from control_marcas import RAZON, paso
from control_treinta import PESOS, clases


K = 109
BASE = Fraction(483, 500)


def raiz_superior(x):
    den = 10**8
    n = isqrt(floor(den**2*x))
    assert Fraction(n*n, den**2) <= x < Fraction((n+1)**2, den**2)
    return Fraction(n+1, den)


def momentos():
    assert 43*81 <= 32*K
    t = raiz_superior(RAZON)
    g = 2*t/(3-t)
    primero = 2*t/3
    # La masa ponderada desde k=2, con recorte después de cuatro.
    cola = Fraction(1, 3)+(g-1)/81
    interior = 2*raiz_superior(K)*(14*Fraction(2, 3)*raiz_superior(Fraction(1, 13))+
        cola*sum(w*raiz_superior(Fraction(1, c)) for w, c in zip((27, 1, 1), PESOS)))/54
    exterior = raiz_superior(Fraction(9, 8))*(15*primero+25*g)/54
    assert interior < Fraction(203, 100) and exterior < Fraction(92, 100)
    assert 4*BASE**2-2 > raiz_superior(3)
    print('Cotas de los dos prefactores por millón', ceil(interior*10**6),
          ceil(exterior*10**6))


def umbrales(filas):
    umbral = {}
    for l, r, y, b, m, j, _ in filas:
        k = 1
        while PESOS[j]*b*RAZON**k < 2*K*(1 << l):
            k += 1
        # En el último exponente admisible, v₃(x+1)≥k-1-m.
        # En los anteriores basta la comparación en el primer resto.
        extra = (y+1)*(1 << l)-b*(r+1)
        assert extra > 0
        assert PESOS[j]*(y+1)*RAZON**(k-2) < 2*K*(r+1)
        alto = b+Fraction(extra, max(r+1, 3**(k-1-m)))
        assert PESOS[j]*alto*RAZON**(k-1) < 2*K*(1 << l)
        umbral[l, r] = k
        assert k-m >= 8
    print('Cortes de k+r por fila', *umbral.values())
    return umbral


def prefijos(filas):
    tabla = umbrales(filas)
    estados = Counter()
    for x in range(0, 1 << 16, 4):
        corte = 1
        for l, r, y, b, m, _, _ in filas:
            if x % (1 << l) != r:
                continue
            z = y+b*(x >> l)
            i = 0
            while i < m and z % 2:
                z = paso(z)
                i += 1
            corte = tabla[l, r]-i
            break
        u = 3*x+2
        p = 0
        for i in range(1, 17):
            p += u % 2
            u = paso(u)
            while 3**(p+corte+1) < 1 << (i+corte+1):
                corte += 1
        estados[p, corte] += 1
    return estados


def precio(estados, d):
    hist = Counter()
    for (_, k), n in estados.items():
        hist[k] += n
    assert sum(hist.values()) == 1 << (d-2)
    return sum(n*(Fraction(35, 54) if k == 1 else Fraction(25, 54*3**(k-1)))
               for k, n in hist.items())/(1 << (d-2))


def directo(filas):
    # Lectura independiente a 16 por dos levantamientos y cocientes de
    # pendientes. Se cuenta fila a fila sin usar la tabla de cortes.
    total = Fraction(0)
    for r in range(0, 1 << 16, 4):
        u = 3*r+2
        v = u+(3 << 16)
        minimo = v-u
        for _ in range(16):
            u, v = paso(u), paso(v)
            minimo = min(minimo, v-u)
        acceso = 0
        for l, x, y, b, m, j, _ in filas:
            if r % (1 << l) == x:
                z = y+b*(r >> l)+1
                s = min(m, (z & -z).bit_length()-1)
                acceso = PESOS[j]*Fraction(b, 1 << l)*RAZON**s
                break
        k = 1
        while (minimo*RAZON**k < 1 << 17 or
               (acceso and acceso*RAZON**k < 2*K)):
            k += 1
        total += Fraction(35, 54) if k == 1 else Fraction(25, 54*3**(k-1))
    return total/(1 << 14)


def verificar(hasta):
    momentos()
    filas = clases(12)
    estados = prefijos(filas)
    anterior = Fraction(1)
    for d in range(16, hasta+1):
        if d > 16:
            nuevos = Counter()
            cortes = {}
            for (p, k), n in estados.items():
                if p not in cortes:
                    # El menor k≥1 con 3^(p+k+1) ≥ 2^(d+k+1).
                    c = 1
                    while 3**(p+c+1) < 1 << (d+c+1):
                        c += 1
                    cortes[p] = c
                nuevos[p, max(k, cortes[p])] += n
                nuevos[p+1, k] += n
            estados = nuevos
        if d not in (16, 32, 64, 128, 256, hasta):
            continue
        e = precio(estados, d)
        if d == 16:
            assert e == directo(filas)
        assert e < anterior and e < Fraction(92, 100)*BASE**(d-2)
        anterior = e
        print('Plazo exterior y densidad', d, e)
        print('Con plazo interior 512, cotas por mil millones', floor(e*10**9),
              ceil((e+Fraction(203, 100)*BASE**510)*10**9))
    for d in (256, 512, 1024):
        print('Plazos iguales y cota por mil millones', d,
              ceil(3*BASE**(d-2)*10**9))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 16:
        parser.error('Se empieza en dieciséis pasos')
    verificar(args.hasta)
