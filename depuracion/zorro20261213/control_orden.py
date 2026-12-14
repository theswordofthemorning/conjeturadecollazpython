"""Dos órdenes de inducción sobre el mismo dominio de Tritonas."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from capturar_20261213 import fila

# Longitud, resto binario inicial. Los x físicos cumplen también 3 | x+1.
RAMAS = ((6, 56), (7, 108))


def valoracion(n, p):
    assert n > 0
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def representante(x, d):
    a = x+1
    while a % (3**(d+1)) == 0:
        a = 2*(a//3)
    return a-1


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def par(x, l):
    inferior, superior = x, 3*x+2
    for _ in range(l):
        inferior, superior = paso(inferior), paso(superior)
    assert inferior == 3*superior+2
    s = 0
    while superior % 2:
        inferior, superior = paso(inferior), paso(superior)
        s += 1
    assert inferior == 3*superior+2
    return s, superior, paso(paso(inferior)) == paso(paso(superior))


def criterio(x, l, k, h):
    # Sólo ve x módulo 2^h y min(k,9).
    t = x >> l
    a = 9*t+9 if l == 6 else 27*t+24
    s = valoracion(a, 2)
    r = min(s, l-4)
    baja = l+r+max(0, k-4) <= 10
    fusion = l+s+2 <= h and (3**s*(a >> s)) % 4 == 3
    return baja, fusion


def origen(r, h, objetivo, k):
    # x+1 ≡ objetivo·3^k módulo 3^(k+1) y x ≡ r módulo 2^h.
    m = 3**(k+1)
    return r+(((objetivo*3**k-1-r)*pow(1 << h, -1, m)) % m << h)


def falla(l, d):
    # Para los s superiores a este tope la prueba ya no cambia.
    tope = max(0, d+l-8)
    suma = Fraction(0)
    for s in range(tope+1):
        p = Fraction(1, 1 << (s+int(s < tope)))
        base = l+min(s, d+l-8)
        k = 1 if base >= 11 else 11-base+d
        suma += p*Fraction(1, 3**(k-1))
    return suma


def barrido():
    # En una vuelta de este módulo se ven todas las combinaciones de F y F₄.
    h = 11
    m = (1 << h)*3**9
    tabla = Counter()
    for l, r in RAMAS:
        inicio = next(x for x in range(r, 3 << l, 1 << l) if x % 3 == 2)
        for x in range(inicio, m, 3 << l):
            k = valoracion(x+1, 3)
            s, v, fusion = par(x, l)
            inicial = representante(x, 4)
            final = representante(v, 4)
            assert valoracion(v+1, 3) == s+8-l
            assert (final < inicial, fusion and l+s+2 <= h) == criterio(x % (1 << h), l, min(k, 9), h)
            assert (v < x) == (l+s < 11)
            tabla[v < x, final < inicial] += 1
    total = sum(tabla.values())
    assert total == 314928
    print('Módulo común', m, 'orígenes en las dos filas físicas', total)
    for anterior in [True, False]:
        for actual in [True, False]:
            n = tabla[anterior, actual]
            print('F antigua y nueva', int(anterior), int(actual), n, Fraction(n, total))
    assert Fraction(sum(n for (a, b), n in tabla.items() if not a), total) == Fraction(1, 24)
    assert Fraction(sum(n for (a, b), n in tabla.items() if not b), total) == Fraction(97, 78732)


def control(hasta, maximo):
    barrido()
    print('d fallos en 6, 7 y mezcla')
    for d in range(7):
        a, b = (falla(l, d) for l, _ in RAMAS)
        print(d, a, b, (2*a+b)/3)
    for x, l in [(4088, 6), (24056, 6), (5228, 7), (69740, 7), (816236, 7)]:
        s, v, c = par(x, l)
        assert x % 3 == 2 and not c
        print('x k s v z w', x, valoracion(x+1, 3), s, v, representante(x, 4), representante(v, 4))
    print('L h masa sin descenso, sólo C y huecos')
    for l, r in RAMAS:
        for h in range(10, hasta+1):
            masa = Counter()
            for k in range(1, 10):
                datos = {}
                for resto in range(r, 1 << h, 1 << l):
                    f, c = criterio(resto, l, k, h)
                    for j in (k, maximo) if k == 9 else (k,):
                        for u in (1, 2):
                            x = origen(resto, h, u, j)
                            assert x % (1 << h) == resto and valoracion(x+1, 3) == j
                            s, v, fusion = par(x, l)
                            assert (f, c) == (representante(v, 4) < representante(x, 4),
                                              fusion and l+s+2 <= h)
                    datos[resto] = f, c
                    masa[f, c] += Fraction(2 if k < 9 else 3, 3**k * (1 << (h-l)))
                yield fila('orden_'+str(l), k, h, datos)
            assert sum(masa.values()) == 1
            assert masa[False, True]+masa[False, False] == falla(l, 4)
            print(l, h, falla(l, 4), masa[False, True], masa[False, False])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--maximo', type=int, required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    if args.hasta < 10 or args.maximo < 10:
        parser.error('Se requieren al menos diez cifras y una valoración de control de al menos diez')
    lineas = [json.dumps(f, separators=(',', ':')) for f in control(args.hasta, args.maximo)]
    if args.salida:
        args.salida.write_text('\n'.join(lineas)+'\n', encoding='utf-8')
