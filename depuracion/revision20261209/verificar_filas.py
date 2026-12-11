"""Cota del lema 2.14 para el tramo anterior a la entrada en [1,D]."""

import argparse
from fractions import Fraction
from math import comb


def suma_filas(inicio, fin):
    """Evalúa la cota voraz y su forma por sumación parcial con denominador 2^fin."""
    total = 0
    por_acumuladas = 0
    for s in range(1, fin + 1):
        capacidad = 2 * 3**(s - 1)
        restante = capacidad
        primero = max(inicio, s)
        anterior = comb(primero - 1, s)
        for j in range(primero, fin + 1):
            celdas = min(restante, comb(j - 1, s - 1))
            total += celdas << (fin - j)
            restante -= celdas
            ocupadas = min(capacidad, comb(j, s) - anterior)
            if restante == 0 or j == fin:
                por_acumuladas += ocupadas << (fin - j)
                break
            por_acumuladas += ocupadas << (fin - j - 1)
    assert total == por_acumuladas
    return Fraction(total, 2**fin)


def verificar():
    inicio, fin = 64, 512
    filas = suma_filas(inicio, fin)
    razon = Fraction(981, 1000)
    assert Fraction(3**3, 2**5) < razon**5
    assert Fraction(5, 4)**5 * Fraction(2, 3)**3 < razon**5
    resto = 2 * razon**(fin + 1) / (1 - razon)
    frontera = Fraction(2 * (inicio + 1), 2**inicio)
    assert filas < Fraction(201, 100) and resto < Fraction(1, 100)
    assert frontera < Fraction(1, 100) and filas + resto + frontera < Fraction(21, 10)
    assert Fraction(21, 10) + Fraction(1228, 2048) < 3
    assert Fraction(21, 10) + Fraction(1843, 2048) < 3 < Fraction(21, 10) + Fraction(1844, 2048)
    print(f"Columnas {inicio}..{fin}: {filas.numerator} / {filas.denominator}")
    print("Filas < 2,01. Cola geométrica < 0,01. Frontera < 0,01.")
    print("Suma alta < 21/10. Suma alta y media < 3 con 1228 impares y corte 2048.")


if __name__ == "__main__":
    argparse.ArgumentParser(description=__doc__).parse_args()
    verificar()
