"""Contrasta la prueba de visita en la última altura anterior al descenso."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache

from cotejar_prefijos_del_maximo import resolver


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def primeros_origenes(tope, completas, limitar_impares=False):
    minimas = {}
    for n in range(1, tope + 1):
        z, r = n, 0
        vistos = set()
        while z not in vistos and (completas or z >= n):
            vistos.add(z)
            if z <= 2 * tope and (not limitar_impares or r < z.bit_length()):
                minimas.setdefault(z, n)
            r += z % 2
            z = paso(z)
    return minimas


@lru_cache(maxsize=65536)
def primera_maximizadora(y):
    s = y.bit_length() - 1
    ganancia, palabras = resolver(y, s, Fraction(1))
    fuentes = []
    for h, r, aditivo in palabras:
        n, resto = divmod((y << h) - aditivo, 3 ** r)
        assert resto == 0 and n > 0 and Fraction(3 ** r, 1 << h) == ganancia
        fuentes.append(n)
    return min(fuentes)


def ganadoras_directas(limite):
    mejores = {}
    for n in range(1, limite + 1):
        z, peso, h = n, 0, 0
        vistos = set()
        while z >= n and z not in vistos:
            vistos.add(z)
            if z <= limite and peso <= z.bit_length() - 1:
                ganancia = Fraction(3 ** peso, 1 << h)
                if z not in mejores or ganancia > mejores[z][0]:
                    mejores[z] = ganancia, n
            peso += z % 2
            h += 1
            z = paso(z)
    return {y: par[1] for y, par in mejores.items()}


def censo(hasta, contraste):
    minimas = primeros_origenes(hasta, False)
    acotadas = primeros_origenes(hasta, False, limitar_impares=True)
    omitidos = set()
    assert primeros_origenes(contraste, True) == primeros_origenes(contraste, False)
    directas = ganadoras_directas(2 * contraste)
    union_menores = {1, 2}
    resultados = Counter()
    fibras = Counter()
    primer_fallo = None
    for m in range(2, hasta + 1):
        x, h, r = m, 0, 0
        vistos = set()
        while x >= m and x not in vistos:
            vistos.add(x)
            y = x
            h += 1
            r += x % 2
            x = paso(x)
        if x >= m:
            resultados['sin descenso'] += 1
            continue
        assert y % 2 == 0 and m <= y < 2 * m
        real = minimas[y] < m
        if m <= contraste:
            assert real == bool(vistos & union_menores)
            z = m
            while z not in union_menores:
                union_menores.add(z)
                z = paso(z)
        resultados['visita real' if real else 'ausencia real'] += 1
        bits = m.bit_length() - 1
        if h > bits + bits // 8:
            resultados['plazo abierto con visita' if real else 'plazo abierto sin visita'] += 1
            continue
        fibras[y] += 1
        testigo = primera_maximizadora(y)
        if y <= 2 * contraste:
            assert testigo == directas[y]
        assert r < y.bit_length() and (testigo < m) == (acotadas[y] < m)
        if testigo >= m:
            assert testigo == acotadas[y] == m
        if testigo < m:
            assert real
            resultados['visita certificada'] += 1
        elif real:
            assert y not in omitidos
            omitidos.add(y)
            resultados['visita omitida'] += 1
            if primer_fallo is None:
                primer_fallo = m, h, y, minimas[y], testigo
        else:
            resultados['sin visita, correcto'] += 1
    print(f'Candidatos 2 a {hasta}. Contraste de órbitas completas hasta {contraste}.')
    for nombre in sorted(resultados):
        print(f'{nombre}: {resultados[nombre]}')
    print(f'Penúltimos sitios distintos de las visitas omitidas: {len(omitidos)}.')
    print(f'Mayor multiplicidad observada a plazo propio: {max(fibras.values())}.')
    print(f'Primer fallo a plazo cerrado (m, D, y, a, b con presupuesto): {primer_fallo}.')
    assert (resultados['visita real'] == resultados['visita certificada']
            + resultados['visita omitida'] + resultados['plazo abierto con visita'])
    assert sum(resultados[n] for n in ('visita real', 'ausencia real', 'sin descenso')) == hasta - 1


def cotejar_rampas(pesos):
    if not pesos:
        return
    clases = []
    for r in pesos:
        potencia = 3 ** r
        k = potencia.bit_length() - 1 - r
        modulo = 3 * potencia
        residuo = (potencia * pow(2, -r, 3) - 1) * pow(2, -k, modulo) % modulo
        assert all(residuo % anterior == resto for anterior, resto in clases)
        clases.append((modulo, residuo))
    modulo, residuo = clases[-1]
    y = residuo + (2 - residuo % 2) * modulo
    assert y > 6 and y % 2 == 0
    for r in pesos:
        potencia = 3 ** r
        k = potencia.bit_length() - 1 - r
        u, resto = divmod((y << k) + 1, potencia)
        m = (u << r) - 1
        assert resto == 0 and u % 2 == 1 and m % 3 == 0 and y // 2 < m <= y
        x = m
        for h in range(r + k):
            assert x >= m and x % 2 == int(h < r)
            x = paso(x)
        assert x == y and paso(x) < m
        print(f'Rampa compartida t={r}, divisiones hasta y={k}, descenso D={r+k+1}.')
    print(f'Blanco par común de {y.bit_length()} bits, en una clase módulo 2·3^{pesos[-1]+1}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--hasta', type=int, required=True)
    ap.add_argument('--contraste', type=int, required=True)
    ap.add_argument('--pesos-compartidos', nargs='*', type=int, default=[])
    args = ap.parse_args()
    if not 2 <= args.contraste <= args.hasta:
        ap.error('Se requiere 2≤contraste≤hasta.')
    if any(r <= 0 for r in args.pesos_compartidos) or sorted(set(args.pesos_compartidos)) != args.pesos_compartidos:
        ap.error('Los pesos compartidos deben ser positivos, distintos y crecientes.')
    cotejar_rampas(args.pesos_compartidos)
    censo(args.hasta, args.contraste)
