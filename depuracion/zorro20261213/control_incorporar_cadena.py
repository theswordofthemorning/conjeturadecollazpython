"""Contar circuitos distintos que incorporan cadenas de mínimos pequeños."""
import argparse
from collections import Counter
from fractions import Fraction

from control_cierre_techo import valor
from control_componente_local import fuentes
from control_emparejar_fuente import grafo, separar
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def revisar(M, R, razones, plazo):
    pares, entradas, cierres, _ = grafo((R-17)//24, -1)
    exigir(not cierres, cierres[:5])
    anteriores = {x: y for x, y in pares.items() if 24*(valor(x)//36)+17 <= M}
    perdidos = set(anteriores.values())
    _, circuitos = separar(pares, entradas)
    vuelta = {}
    for ciclo in circuitos:
        n = max(valor(x)//36 for x in ciclo)
        if 24*n+17 > M:
            for x in ciclo:
                vuelta[x] = n, len(ciclo)
    muestras = []
    for m, _ in fuentes(M):
        if m in perdidos:
            continue
        x = m
        longitud = 1
        while x in anteriores:
            x = anteriores[x]
            exigir(vuelta.get(x) == vuelta.get(m), (M, m, x))
            longitud += 1
        if m in vuelta:
            n, cantidad = vuelta[m]
            exigir(longitud <= cantidad, (m, n, cantidad))
            y = m
            for j in range(plazo+1):
                k = indice_exterior(24*n+16, y)
                if k is not None:
                    exigir(k == n and y > M, (m, n, k, y))
                    break
                y = paso(y)
            else:
                raise ArithmeticError((M, m, n))
        else:
            n = None
        muestras.append((m, longitud, n))
    for K in razones:
        X = M//K
        todos = [(l, n) for m, l, n in muestras if m <= X]
        cuenta = Counter(n for l, n in todos if n is not None)
        print(X, M, R, len(todos), sum(cuenta.values()), len(cuenta),
              max(cuenta.values(), default=0),
              max((l for l, n in todos if n is not None), default=0))


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--techos', type=int, nargs='+', required=True)
    p.add_argument('--factor', type=int, required=True)
    p.add_argument('--razones', type=int, nargs='+', required=True)
    p.add_argument('--plazo', type=int, required=True)
    a = p.parse_args()
    exigir(min(a.factor, *a.techos, *a.razones) >= 1 and a.plazo >= 0, vars(a))
    c = Fraction(807609095740, 10**12)
    exigir(c/41 > Fraction(1969, 100000), c)
    exigir(2/c < Fraction(247645, 100000), c)
    exigir(Fraction(19499, 20501) > Fraction(951, 1000), c)
    print('X M R mínimos incorporados circuitos máximo_juntos máxima_longitud_incorporada')
    for M in a.techos:
        revisar(M, a.factor*M, a.razones, a.plazo)


if __name__ == '__main__':
    main()
