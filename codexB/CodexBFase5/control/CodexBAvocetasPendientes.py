"""Verificación del filtro de pesos desde 26 para R1057 y R1083.

El archivo de entrada se obtiene concatenando salidas íntegras de
CodexBAvocetasPendientes.cpp en rangos consecutivos. Se requieren las
filas finales de cada rango. El cotejo opcional con GMP calcula los
determinantes completos con enteros de millones de bits.
"""

import argparse
from fractions import Fraction
from pathlib import Path


def exige(g, *datos):
    if not g:
        raise ValueError(datos)


def normal(a, n, bits):
    # Calcula 3**a por cuadrados, redondeando a bits significativos.
    if a == 0:
        return 1, 1, -n
    l, h, k = normal(a // 2, 0, bits)
    f = 3 if a % 2 else 1
    p, q = l * l * f, h * h * f
    s = max(0, q.bit_length() - bits)
    return p >> s, -((-q) >> s), 2 * k + s - n


def pendiente(a, n, bits):
    l, u, k = normal(a, n, bits)
    escala = Fraction(2) ** k
    return l * escala, u * escala


def distancia(datos, bits):
    p, q, n, a, r, s, m, b = datos
    A, B = pendiente(a, n, bits), pendiente(b, m, bits)
    extremos = [(p - r) * x * y + (s - p) * x + (r - q) * y + (q - s) for x in A for y in B]
    minimo = max(Fraction(0), min(extremos), -max(extremos))
    margen = minimo / ((1 + A[1]) * (1 + B[1]))
    # R1057: 2**w * margen <= 32.
    if not margen:
        raise ValueError(("sin separación", datos))
    exponente = (32 * margen.denominator // margen.numerator).bit_length() - 1
    return exponente


def entero(datos):
    from gmpy2 import mpz
    p, q, n, a, r, s, m, b = datos
    # Evaluación de la identidad factorizada del determinante,
    # independiente de los intervalos para las potencias.
    A, B = mpz(3) ** a, mpz(3) ** b
    L, V = mpz(1) << n, mpz(1) << m
    det = (p * A - q * L) * (B - V) - (r * B - s * V) * (A - L)
    producto = (A + L) * (B + V)
    exige(det != 0, datos, "determinante nulo")
    return int(((producto << 5) // abs(det)).bit_length() - 1)


def revisa(ruta, desde, hasta, gmp):
    inicio = desde
    posibles = set()
    total = 0
    print("inicio fin primeras busquedas cruces candidatas cota_mayor")
    for linea in ruta.read_text(encoding="ascii").splitlines():
        campos = linea.split()
        if campos[:1] == ["candidata"]:
            datos = tuple(map(int, campos[1:]))
            exige(len(datos) == 8 and datos not in posibles, linea)
            posibles.add(datos)
            continue
        exige(len(campos) == 13 and campos[0] == "pesos" and
              campos[3::2] == ["primeras", "busquedas", "cruces", "candidatas", "minimo"], linea)
        u, v = map(int, campos[1:3])
        x, y, z, cantidad, minimo = map(int, campos[4::2])
        exige(inicio == u <= v and cantidad == len(posibles), linea, inicio)
        exige(0 < 2 * x <= y and z >= cantidad and minimo > 0, linea)
        tope = 0
        for datos in sorted(posibles):
            p, q, n, a, r, s, m, b = datos
            exige(sorted((p, q, r, s)) == [0, 1, 2, 3] and p * q > 0, datos)
            exige(0 <= a <= min(n, v) and 0 <= b <= min(m, v) and
                  1 <= n < 4 * v + 2 and 1 <= m < 4 * v + 2, datos)
            exige((a - b) * (n - m) >= 0 and abs(a - b) <= abs(n - m), datos)
            cotas = [distancia(datos, bits) for bits in (120, 180, 300)]
            if gmp:
                cotas.append(entero(datos))
            exige(len(set(cotas)) == 1 and cotas[0] < u, linea, datos, cotas)
            tope = max(tope, cotas[0])
        print(u, v, x, y, z, cantidad, tope if cantidad else "-", flush=True)
        total += cantidad
        inicio = v + 1
        posibles.clear()
    exige(inicio == hasta + 1 and not posibles, "tabla incompleta", inicio)
    print("descartadas", total, "pesos", desde, hasta, "gmp", int(gmp))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("ruta", type=Path)
    p.add_argument("--desde", type=int, default=26)
    p.add_argument("--hasta", type=int, default=100000000)
    p.add_argument("--gmp", action="store_true")
    a = p.parse_args()
    exige(2 <= a.desde <= a.hasta, "rangos")
    revisa(a.ruta, a.desde, a.hasta, a.gmp)


if __name__ == "__main__":
    main()
