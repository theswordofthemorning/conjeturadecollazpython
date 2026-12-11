"""Verifica anclas ganadoras positivas y certificados de concentración ternaria."""
import argparse
from fractions import Fraction


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def penultimo(m):
    x, r, h, vistos = m, 0, 0, set()
    while paso(x) >= m:
        if x in vistos:
            raise ValueError('La semilla entra en un ciclo sin descenso.')
        vistos.add(x)
        r += x % 2
        h += 1
        x = paso(x)
    return x, h, r


def ganadora(y):
    maximo, menor = Fraction(1), y
    for n in range(1, y + 1):
        x, h, r, vistos = n, 0, 0, set()
        while x >= n and x not in vistos:
            if x == y:
                g = Fraction(3**r, 1 << h)
                if g > maximo or g == maximo and n < menor:
                    maximo, menor = g, n
                break
            vistos.add(x)
            r += x % 2
            h += 1
            x = paso(x)
    return maximo, menor


def corte_impares(y, limite):
    x = paso(y)
    vistos = set()
    while x != y and x not in vistos:
        vistos.add(x)
        x = paso(x)
    if x == y:
        raise ValueError('Este cálculo de corte necesita un ancla no cíclica.')
    memoria = {y: 0}
    peso_maximo, entradas = 0, 0
    for n in range(1, limite + 1, 2):
        x = n
        camino = {}
        while x not in memoria and x not in camino:
            camino[x] = x % 2
            x = paso(x)
        r = memoria.get(x, -1)
        for z, impar in reversed(camino.items()):
            if r >= 0:
                r += impar
            if z <= limite:
                memoria[z] = r
        if r >= 0:
            entradas += 1
            peso_maximo = max(peso_maximo, r)
    return peso_maximo + 1, entradas


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--semillas', nargs='+', type=int, required=True)
    ap.add_argument('--colas', nargs='*', default=[], help='semilla,tope de orígenes')
    args = ap.parse_args()
    for m in args.semillas:
        if m < 2:
            ap.error('Se necesitan semillas mayores que uno.')
        y, h, r = penultimo(m)
        g, elegida = ganadora(y)
        print(f'm={m}, penúltimo={y}, reloj={h}, impares={r}, '
              f'ganancia={g}, menor maximizadora={elegida}.')
    for par in args.colas:
        m, limite = map(int, par.split(','))
        if m < 2 or limite < 1:
            ap.error('Se necesita semilla≥2 y tope positivo.')
        y, h, r = penultimo(m)
        g, elegida = ganadora(y)
        assert elegida == m and g == Fraction(3 ** r, 1 << h) < 2
        s, entradas = corte_impares(y, limite)
        s = max(s, r + 1)
        fallo = (y/g)**2 / limite
        print(f'm={m}, impares positivos examinados hasta {limite}, '
              f'{entradas} alcanzan y, trits del blanco={s}, '
              f'trits del origen={s-r}, fallo condicional ≤{fallo}.')
