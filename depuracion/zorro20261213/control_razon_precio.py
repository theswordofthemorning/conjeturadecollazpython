"""Pendientes afines de los precios de conexión con un menor."""
import argparse
from collections import Counter
from fractions import Fraction as Q

from control_emparejar_fuente import parejas
from control_ley_longitud import terminales
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def marca(M, x, plazo):
    y = x
    g = Q(1)
    for _ in range(plazo+1):
        k = indice_exterior(M, y)
        if k is not None:
            for _ in range(2):
                g *= Q(3 if y % 2 else 1, 2)
                y = paso(y)
            exigir(y == 27*k+20, (M, x, k, y))
            return k, g
        g *= Q(3 if y % 2 else 1, 2)
        y = paso(y)
    raise ArithmeticError((M, x, plazo))


def razon(n, a, b, plazo):
    M = 24*n+16
    k, g = marca(M, max(a, b), plazo)
    if a > b:
        exigir(k == n, (n, a, b, k))
        return Q(8, 9)*g
    d = 18*n+13
    j, f = (k, g) if d == b else marca(M, d, plazo)
    exigir(k == j and k > n, (n, a, b, k, j))
    return Q(4, 3)*g/f


def revisar(hasta, plazo, cortes):
    histograma = Counter()
    perdidos = {}
    for n, a, b in parejas(hasta):
        exigir(a != b, (n, a))
        m, c = max(a, b), 24*n+17
        q = razon(n, a, b, plazo)
        exigir(4*m <= 3*c+1 and m not in perdidos, (n, m))
        histograma[q] += 1
        perdidos[m] = c
    M = 24*hasta+17
    print('activaciones', hasta+1, 'techo', M, 'razones distintas', len(histograma))
    print('más frecuentes', ' '.join(f'{q}={v}' for q, v in histograma.most_common(10)))
    print('X M mínimos piso_de_1000X²/M')
    for k in cortes:
        X = M//k
        if X < 2:
            continue
        cuenta = terminales(X)-sum(m <= X for m in perdidos)
        print(X, M, cuenta, 1000*X*X//M)
    a = Q(3524032414, 10**10)*Q(48361940404752, 10**15)
    b = Q(5403433441, 10**10)*Q(48361940404760, 10**15)
    exigir(Q(17042904559, 10**12) < a < b < Q(26132052606, 10**12), (a, b))
    print('extremos exteriores de cκ', a, b, 'y de 24cκ', 24*a, 24*b)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--plazo', type=int, required=True)
    p.add_argument('--cortes', type=int, nargs='+', required=True)
    a = p.parse_args()
    exigir(min(a.hasta, a.plazo) >= 0 and min(a.cortes) > 0, vars(a))
    revisar(a.hasta, a.plazo, a.cortes)


if __name__ == '__main__':
    main()
