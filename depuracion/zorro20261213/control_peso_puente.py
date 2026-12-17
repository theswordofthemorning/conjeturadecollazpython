"""Control entero de las fibras, las continuaciones binarias y el coste de cadenas."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from math import comb


def margenes():
    assert 2 ** 79247 < 3 ** 50000 < 2 ** 79249
    assert 10000 ** 10000 > 2 ** 9545 * 6248 ** 6248 * 3752 ** 3752
    assert 960225 * 455 < 437 * 1000000
    assert 1 - F(9163, 10000) == F(837, 10000)
    for k, ahorro in [(205, 838), (375, 438)]:
        n = 1750
        assert 2 ** (n - ahorro) * k ** k * (n - k) ** (n - k) > n ** n
    assert F(175, 1000) - F(205 + 375, 10000) == F(117, 1000)
    for coste, minimo in [(84, 240), (44, 280)]:
        assert 415 * 790 - coste * 1000 > minimo * 1000
    corto = F(795, 1000) + F(1375, 10000) * F(1584, 1000) - F(1375 + 440, 4150)
    vuelta = F(1, 1000) + F(585, 1000) * (F(12, 10) - F(24, 100))
    assert corto > F(575, 1000) > vuelta
    assert F(999, 1000) - F(175, 1000) > F(1, 1000) + F(585, 1000) * F(12, 10)
    print("Cotas de ahorro por h en diezmilésimas", 838, 438)
    print("Altura mínima del segundo lado y máximo de retorno desde el primero", corto, vuelta)


def orbita(x, pasos):
    sitios, pesos = [x], [0]
    for _ in range(pasos):
        paridad = x % 2
        x = ((1 + 2 * paridad) * x + paridad) // 2
        sitios.append(x)
        pesos.append(pesos[-1] + paridad)
    return sitios, pesos


def fibras(bits):
    total = conjuntos = repetidas = 0
    for n in range(bits + 1):
        conteo = [0] * (n + 1)
        grupos = defaultdict(list)
        for x in range(2 ** n, 2 ** (n + 1)):
            t, w = orbita(x, n)
            conteo[w[-1]] += 1
            grupos[t[-1], w[-1]].append((x, min(t)))
            total += 1
        assert conteo == [comb(n, k) for k in range(n + 1)]
        assert sum(c * 2 ** (n - k) for k, c in enumerate(conteo)) == 3 ** n
        for (y, w), datos in grupos.items():
            conjuntos += 1
            repetidas += len(datos) > 1
            minimo = min(m for _, m in datos)
            # Si 3m>n, la desigualdad telescópica del texto encierra
            # todos los orígenes de esta fibra en un intervalo racional.
            if 3 * minimo > n:
                for x, _ in datos:
                    assert (3 * minimo - n) * 2 ** n * y <= 3 * minimo * 3 ** w * x
                    assert 3 ** w * x <= 2 ** n * y
                assert 3 * minimo * 3 ** w * (datos[-1][0] - datos[0][0]) <= n * 2 ** n * y
    print("Bits, trayectorias, fibras y fibras múltiples", bits, total, conjuntos, repetidas)


def cadenas(n, plazo):
    origenes = range(1, n + 1)
    tramos = {x: orbita(x, 1 + 2 * plazo) for x in origenes}
    llegadas = defaultdict(list)
    for x in origenes:
        for i, sitio in enumerate(tramos[x][0][:2]):
            llegadas[sitio].append((x, i))
    vecinos = defaultdict(list)
    for z in origenes:
        t, w = tramos[z]
        for l in range(plazo + 1):
            for x, i in llegadas[t[l]]:
                for r in range(plazo + 1):
                    vecinos[t[r]].append((x, i, r - l, w[r] - w[l]))
    casos = centro = estrictas = 0
    for lista in vecinos.values():
        for x, i, a, p in lista:
            for y, j, b, q in lista:
                tope = max(0, a, a - b)
                m, k = i + tope, j + tope - a + b
                tx, wx = tramos[x]
                ty, wy = tramos[y]
                assert tx[m] == ty[k]
                izq = wx[m] - wx[i]
                der = wy[k] - wy[j]
                avance = max(0, p) + max(0, -q)
                retroceso = max(0, -p) + max(0, q)
                assert 0 <= avance - izq == retroceso - der
                if a > 0 and b > 0:
                    assert (izq, der) == (p, q)
                    centro += 1
                estrictas += avance > izq
                casos += 1
    print("Cadenas, máximos centrales estrictos y cobros con exceso", casos, centro, estrictas)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--bits", type=int, required=True)
    opciones.add_argument("--origenes", type=int, required=True)
    opciones.add_argument("--plazo", type=int, required=True)
    arg = opciones.parse_args()
    assert arg.bits >= 0 and arg.origenes > 0 and arg.plazo >= 0
    margenes()
    fibras(arg.bits)
    cadenas(arg.origenes, arg.plazo)
