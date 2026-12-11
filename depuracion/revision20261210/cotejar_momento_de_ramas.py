"""Primer momento por longitud física, enumerando ramas inversas que terminan en V."""
import argparse
from fractions import Fraction
from math import comb


def rama(y, impar):
    z = (2*y-1)//3 if impar else 2*y
    pasos = 1
    while z % 9 not in (2, 8):
        z *= 2
        pasos += 1
    return z, pasos


def conteos(y, n, tope):
    valores = [0] * (tope + 1)
    pendientes = [(y, 0, 0)]
    for sitio, impares, reloj in pendientes:
        for impar in (False, True):
            hijo, pasos = rama(sitio, impar)
            fin = reloj + pasos
            if fin > tope:
                continue
            if impares + impar == n:
                valores[fin] += 1
            elif fin < tope:
                pendientes.append((hijo, impares + impar, fin))
    return valores


def prediccion(tipo, n, h):
    bases = (1, 2) if tipo == 2 else (0, 5)
    total = 0
    for b in bases:
        for salto in (1, 1, 3):
            for resto in range(h - b - salto, -1, -6):
                if n == 1:
                    total += int(resto == 0)
                elif resto >= n-1:
                    total += comb(resto-1, n-2)
    return Fraction(total, 3**n)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--impares", required=True, type=int)
    parser.add_argument("--pasos", required=True, type=int)
    datos = parser.parse_args()
    n, tope = datos.impares, datos.pasos
    if n < 1 or tope < 1:
        parser.error("Ambos parámetros deben ser positivos.")
    for tipo in (2, 8):
        suma = [0] * (tope + 1)
        for y in range(tipo, 3**(n+2), 9):
            suma = [a+b for a, b in zip(suma, conteos(y, n, tope))]
        for h, cantidad in enumerate(suma):
            assert Fraction(cantidad, 3**n) == prediccion(tipo, n, h)
        print(tipo, n, tope, sum(suma))
