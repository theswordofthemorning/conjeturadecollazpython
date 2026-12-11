"""Coteja la cota por impares distintos y el corte de Pandas con enteros exactos."""

import argparse
from fractions import Fraction
from math import comb, prod


def producto_impar(impares):
    return prod((Fraction(3 * x + 1, 3 * x) for x in impares), start=Fraction(1))


def trayectoria_clasica(semilla, limite):
    x = semilla
    impares = []
    divisiones = 0
    for _ in range(limite + 1):
        if x == 1:
            return impares, divisiones
        if x % 2:
            impares.append(x)
            x = 3 * x + 1
        else:
            divisiones += 1
            x //= 2
    raise ValueError(f"{semilla} excede el horizonte clásico de {limite} pasos")


def cotejar_tramos(semilla, umbral, limite):
    impares, divisiones = trayectoria_clasica(semilla, limite)
    x = semilla
    altos, cola = [], []
    entro = False
    for _ in range(divisiones):
        entro = entro or x <= umbral
        if x % 2:
            (cola if entro else altos).append(x)
            x = 3 * x + 1
        x //= 2
    assert x == 1 and altos + cola == impares and len(set(impares)) == len(impares)
    residuo = Fraction(2**divisiones, 3**len(impares) * semilla)
    prefijo = producto_impar(altos)
    resto = producto_impar(cola)
    assert prefijo * resto == residuo
    suma = sum((Fraction(1, x) for x in altos), start=Fraction(0))
    if suma < 3:
        assert prefijo * (1 - suma / 3) <= 1
    assert resto**6 <= len(cola) + 1
    return residuo, len(altos), len(cola)


def verificar(maximo, umbral, limite):
    # Coeficientes de (j+1)(6j+3)^6 - j(6j+4)^6, en orden creciente.
    a = [comb(6, i) * 6**i * 3**(6-i) for i in range(7)]
    b = [comb(6, i) * 6**i * 4**(6-i) for i in range(7)]
    diferencia = [u + v - w for u, v, w in zip(a + [0], [0] + a, [0] + b)]
    assert diferencia == [729, 5381, 15624, 22140, 15120, 3888, 0, 0]
    tope = Fraction(94, 25)**6
    assert 2825 < tope < 2826
    assert Fraction(50, 47)**6 * 2825 < 4**6 < Fraction(50, 47)**6 * 2826

    max_residuo = Fraction(0)
    testigos = []
    casos = set()
    for semilla in range(1, maximo + 1):
        residuo, altos, cola = cotejar_tramos(semilla, umbral, limite)
        casos.add((altos > 0, cola > 0))
        if residuo > max_residuo:
            max_residuo = residuo
            testigos = []
        if residuo == max_residuo:
            testigos.append(semilla)
    if maximo == 2047:
        assert max_residuo == Fraction(2**61, 3**32 * 993) < Fraction(4, 3)
        assert testigos == [993, 1986]
    print(f"Semillas 1..{maximo}, corte de ensayo {umbral}, horizonte clásico {limite}.")
    print(f"Máximo exacto {max_residuo}, semillas {testigos}.")
    print(f"Presencia de impares (prefijo, cola): {sorted(casos)}.")
    print(f"(94/25)^6 = {tope}. Presupuesto suficiente: 2824 impares en la cola.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--maximo", type=int, required=True)
    parser.add_argument("--umbral", type=int, required=True)
    parser.add_argument("--pasos", type=int, required=True)
    args = parser.parse_args()
    if min(args.maximo, args.umbral) < 1 or args.pasos < 0:
        parser.error("Se requieren máximo y umbral positivos y pasos no negativos.")
    verificar(args.maximo, args.umbral, args.pasos)
