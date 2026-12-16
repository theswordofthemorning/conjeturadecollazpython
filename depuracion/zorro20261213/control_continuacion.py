"""Controles finitos de la barrera, las dos inversiones y el descenso."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache

from saltos_simultaneos import leer


@cache
def inversa(h, y):
    if y % 3 == 0:
        return 0
    if h == 0:
        return 1
    masa = 71*inversa(h-1, 2*y)
    if y % 3 == 2:
        masa += 87*inversa(h-1, (2*y-1)//3)
    return masa


def arbol(h, tope):
    # Si T^h(x) <= tope, entonces x <= tope*2^h.
    sumas = Counter()
    for x in range(1, (tope << h)+1):
        if x % 3:
            sitios, pesos = leer(x, h)
            if sitios[-1] <= tope:
                sumas[sitios[-1]] += 71**(h-pesos[-1])*87**pesos[-1]
    for y in range(1, tope+1):
        assert sumas[y] == inversa(h, y)
    print('Árbol', h, tope, sum(sumas.values()))
    inversa.cache_clear()


def contraste(h, r):
    plazo = h+h//4
    tope = 0
    while 9**(tope+1) <= 4**plazo:
        tope += 1
    cuentas = Counter()
    for k in range(2**h, 2**(h+1)):
        x = 9*k+r
        sitios, w = leer(x, plazo)
        masa = 2**(h-w[h])
        cuentas['masa'] += masa
        cola = 1000*(w[plazo]-w[h]) <= 156*h
        assert sitios[h] <= 19*3**w[h]
        margen = libre = True
        for d in range(1, tope+1):
            y = (9**d*(4*x+1)-1)//4
            camino, v = leer(y, plazo)
            niveles = [2*d+b-a for a, b in zip(w, v)]
            bueno = min(niveles[:h+1]) > 0 and 1000*niveles[h] > 156*h
            if bueno and cola:
                assert min(niveles) > 0
            margen &= bueno
            libre &= set(sitios).isdisjoint(camino)
            if d == 1:
                bajan = max(sitios[h], camino[h]) < x
        cuentas['libres'] += libre
        if margen and cola:
            cuentas['filtrados'] += 1
            cuentas['peso'] += masa
            cuentas['sin_encuentro'] += libre
            cuentas['dos_menores'] += libre and bajan
    assert cuentas['masa'] == 3**h
    print(h, plazo, r, tope, *(cuentas[c] for c in
          ('libres', 'filtrados', 'sin_encuentro', 'dos_menores', 'peso', 'masa')))


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--alturas', nargs='+', type=int, required=True)
    p.add_argument('--arbol', type=int, required=True)
    p.add_argument('--tope', type=int, required=True)
    args = p.parse_args()
    if not __debug__ or min(args.alturas) < 2 or args.arbol < 0 or args.tope < 1:
        p.error('Usar Python sin -O, alturas ≥2, profundidad ≥0 y tope ≥1.')
    for h in range(args.arbol+1):
        arbol(h, args.tope)
    print('h H r dmax libres margen_y_cola de_ellos_libres también_bajan peso_filtrado masa')
    for h in args.alturas:
        for r in (2, 8):
            contraste(h, r)
