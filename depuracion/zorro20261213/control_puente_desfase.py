"""Contraste de plazos relativos, alturas y cadenas de contactos de T."""

import argparse
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def margenes():
    error = F(1127, 49850)
    bajo = F(24954, 100000) * (1 - error) / 2 * F(960, 1000)
    alto = F(1, 4) * (1 + error) / 2 * F(960225, 1000000)
    resto = F(4, 11) * (F(16, 1000) - F(1, 1250)) - F(1, 4) * error * F(960225, 1000000)
    assert bajo > F(117, 1000) and alto < F(123, 1000) and resto > F(1, 10000)
    print("Ganancias mínima y máxima, margen YZ", bajo, alto, resto)
    assert 3 ** 200 < 2 ** 317
    x = 1 - F(9, 40000)
    yz = x - F(317, 200) * (F(123, 1000) + F(6, 1000))
    assert x > F(999, 1000) and yz > F(795, 1000)
    print("Alturas mínimas en la fecha base, salvo o(1)", x, yz)
    for corta, larga, extra in ((999, 795, 117), (795, 999, 117), (795, 795, 1)):
        vuelta = F(117, 200) * (2150 - larga)
        holgura = (corta - extra - vuelta) / 1000
        assert holgura > 0
        print("Margen de retorno", corta, larga, holgura)


def extra_yz(h, d):
    return h // 10000 + 4 * (h // 1250 - d) // 11


def plazos():
    periodo = 1320000
    for h in range(periodo, 2 * periodo, 5):
        base = 9 * h // 40000
        ultimo = h // 1250
        assert 0 <= extra_yz(h, ultimo) <= extra_yz(h, 0) <= h // 1000
        for d, mejora in ((9 * h // 20000, 0), (h // 5000, h // 3000)):
            assert d <= ultimo and base - d + extra_yz(h, d) >= mejora
    print("Redondeos de los dos plazos comunes", periodo // 5)


def trayecto(x, pasos):
    valores = [x]
    for _ in range(pasos):
        x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
        valores.append(x)
    return valores


def alineaciones(alturas):
    rutas = 0
    for h in alturas:
        s = (2 * h + 124) // 125
        r = 3 * (h + 5) // 200 + 1
        ternario = 3 ** (r + 6)
        v = 8 * pow(2 ** s, -1, ternario) % ternario
        v += ternario * ((-(3 ** s * v + 1) * pow(3 ** s * ternario, -1, 2 ** 30)) % 2 ** 30)
        periodo = ternario * 2 ** 30
        inicio = 6 * 2 ** (h - s) + 1
        v += ((inicio - v + periodo - 1) // periodo) * periodo
        z = 2 ** s * v
        t = (z - 8) // 9
        assert 9 * t + 8 == z and t % 3 ** (r + 4) == 0
        assert 16 * 2 ** h <= 24 * t + 19 < 32 * 2 ** h
        x, y = 3 ** s * v - 1, 3 ** (s - 1) * v - 1
        assert (x + 2) % 2 ** 30 == 0 and v % 2 == 1
        assert trayecto(9 * t + 7, s)[-1] == x
        assert trayecto(81 * t + 64, s)[-1] == y
        negativos = trayecto(-17, s)
        for d in range(s - 6):
            a = s - d - 1
            m = 3 ** d * z // 2 ** (d + 7)
            k, l = 64 * m - 1, 384 * m - 2
            pares = sum(g % 2 == 0 for g in negativos[:a])
            objetivo = 3 ** (s + 3 - pares) * v + negativos[a]
            for indice, fecha, izq, b, c, f, g in (
                    (k, a, x, d + 2, 2, d + 4, 17),
                    (l, a + 1, y, d + 3, 11, d + 5, 98)):
                u, w = 9 * indice + 7, 81 * indice + 64
                assert u + c == 2 ** fecha * 3 ** b * v
                assert w + g == 2 ** fecha * 3 ** f * v
                assert trayecto(u, fecha)[-1] == izq
                assert trayecto(w, fecha)[-1] == objetivo
            rutas += 1
    print("Alturas y rutas K,L con alineaciones exactas", alturas, rutas)


def diferencias(limite, cantidad):
    total = 0
    for largo in range(cantidad + 1):
        for pasos in product(range(-limite, limite + 1), repeat=largo):
            fecha = cima = 0
            for paso in pasos:
                fecha += paso
                cima = max(cima, fecha)
            u = v = 0
            for paso in reversed(pasos):
                avance = paso + u
                u, v = max(0, avance), v + max(0, -avance)
            assert (u, v) == (cima, cima - fecha)
            assert u <= sum(max(0, p) for p in pasos)
            assert v <= sum(max(0, -p) for p in pasos)
            total += 1
    print("Secuencias firmadas, magnitud, longitud y cuenta", limite, cantidad, total)


def contactos(n, plazo):
    # Enlaces exteriores en 0 y 1. Se incluyen repeticiones, fechas cero y el ciclo.
    origenes = range(1, n + 1)
    tramos = {x: trayecto(x, 1 + 2 * plazo) for x in origenes}
    llegadas = defaultdict(list)
    for x in origenes:
        for i, sitio in enumerate(tramos[x][:2]):
            llegadas[sitio].append((x, i))
    vecinos = defaultdict(list)
    uno = dos = central = 0
    for z in origenes:
        for l in range(plazo + 1):
            for x, i in llegadas[tramos[z][l]]:
                for r in range(plazo + 1):
                    sitio = tramos[z][r]
                    vecinos[sitio].append((x, i, r - l))
                    for y, j in llegadas[sitio]:
                        assert tramos[x][i + max(0, r - l)] == tramos[y][j + max(0, l - r)]
                        uno += 1
    cortes = {(x, y) for x in origenes for y in origenes
              if set(tramos[x][:2]).isdisjoint(tramos[y])
              and set(tramos[y][:2]).isdisjoint(tramos[x])}
    for lista in vecinos.values():
        for (x, i, a), (y, j, b) in product(lista, repeat=2):
            pico = max(0, a, a - b)
            assert tramos[x][i + pico] == tramos[y][j + pico - a + b]
            dos += 1
            if (x, y) in cortes:
                assert i + a > 1 and j + b > 1
                central += 1
    print("Orígenes y plazo local", n, plazo)
    print("Cadenas de uno y dos intermediarios, casos de dos bajo corte", uno, dos, central)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--alturas", nargs="+", type=int, required=True)
    opciones.add_argument("--salto", type=int, required=True)
    opciones.add_argument("--longitud", type=int, required=True)
    opciones.add_argument("--origenes", type=int, required=True)
    opciones.add_argument("--plazo", type=int, required=True)
    arg = opciones.parse_args()
    assert all(h >= 500 and h % 5 == 0 for h in arg.alturas)
    assert min(arg.salto, arg.longitud, arg.plazo) >= 0 and arg.origenes >= 1
    margenes()
    plazos()
    alineaciones(arg.alturas)
    diferencias(arg.salto, arg.longitud)
    contactos(arg.origenes, arg.plazo)
