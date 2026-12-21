"""Comprueba las sumas, los bordes de las palabras y los cortes por simulación."""
import argparse
from collections import Counter, defaultdict
from math import comb
from fractions import Fraction


def leer(x, m):
    valores = [x]
    unos = ceros = peso = codigo = 0
    maximo = Fraction(1)
    p = 1
    for i in range(m):
        y = valores[-1]
        bit = y % 2
        codigo = 2 * codigo + bit
        peso += bit
        z = (3 * y + 1) // 2 if bit else y // 2
        valores.append(z)
        unos += bit == z % 2 == 1
        ceros += bit == z % 2 == 0
        p *= 3 if bit else 1
        if (2 << i) * maximo.denominator > p * maximo.numerator:
            maximo = Fraction(2 << i, p)
        assert unos + i + 1 + x % 2 == ceros + 2 * peso + z % 2
    y = valores[-1]
    if x % 2 == y % 2 == 1:
        t = x
        cuenta = exceso = pasos = 0
        for _ in range(peso):
            u = 3 * t + 1
            v = (u & -u).bit_length() - 1
            t = u >> v
            cuenta += v == 1
            exceso += max(v - 2, 0)
            pasos += v
        assert (t, pasos, cuenta, exceso) == (y, m, unos, ceros)
    return y, peso, codigo, (1 << m) * maximo.denominator == p * maximo.numerator


def comprobar(a, m):
    n = 1 << m
    correccion = factor = 0
    vistos = bytearray(n)
    fibras = defaultdict(list)
    maximos = Counter()
    clases = Counter()
    for x in range(a, a + n):
        y, w, codigo, record = leer(x, m)
        assert not vistos[codigo]
        vistos[codigo] = 1
        clases[w] += 1
        g = 3**w
        c = n * y - g * x
        assert c >= 0 and y // g == x // n
        correccion += c
        factor += g
        fibras[w, y].append(c)
        if record:
            assert g <= n and 2 * c <= m * n
            assert 2 * g * a <= 2 * n * y <= 2 * g * (a + n) + m * n
            maximos[w, y] += 1
    assert all(vistos) and all(clases[w] == comb(m, w) for w in range(m + 1))
    assert factor == n**2 and 4 * correccion == m * n**2
    momento = 0
    for (w, y), valores in fibras.items():
        g = 3**w
        k = len(valores)
        assert g * k * (k - 1) <= 2 * sum(valores)
        assert all(u >= v + g for u, v in zip(valores, valores[1:]))
        assert 2 * g * (maximos[w, y] - 1) <= m * n
        momento += g * k**2
    assert 2 * momento <= (m + 2) * n**2
    for corte in (0, 1, 4, 16):
        marcas = [(w, y) for w, y in fibras if y % 17 <= corte]
        total = sum(len(fibras[f]) for f in marcas)
        assert 2 * 3**m * total**2 <= (m + 2) * n**2 * sum(3**(m - w) for w, _ in marcas)
    print(a, m, len(fibras), momento, max(map(len, fibras.values())),
          sum(maximos.values()), max(maximos.values()), sep=",")


if __name__ == "__main__":
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--ancho", type=int, required=True)
    argumentos.add_argument("--origen", type=int, required=True)
    opciones = argumentos.parse_args()
    print("inicio,m,fibras,segundo_momento,multiplicidad_maxima,inicios_record,multiplicidad_record")
    for origen in (0, 1, opciones.origen):
        for ancho in range(opciones.ancho + 1):
            comprobar(origen, ancho)
