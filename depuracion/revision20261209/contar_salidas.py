"""Cuenta las salidas de Leen anteriores al horizonte, con dos métodos exactos."""

import argparse
from collections import Counter
from fractions import Fraction


def paso(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def por_residuos(t):
    salidas = fusiones = 0
    for n in range(2**t):
        x, y = n, n + 1
        impares_x = impares_y = 0
        for _ in range(t):
            if impares_x == impares_y and (x - y) % 2:
                salidas += 1
            impares_x += x % 2
            impares_y += y % 2
            x, y = paso(x), paso(y)
        fusiones += x == y and impares_x == impares_y
    return salidas, fusiones


def hijos(nivel, c):
    if c % 2 == 0:
        return (nivel, c // 2), (nivel, (3 * c + 1 - 3**nivel) // 2)
    if nivel == 0:
        return (1, (3 * c + 1) // 2), (1, (1 - 3 * c) // 2)
    subida = (nivel + 1, (3 * c + 1) // 2)
    if nivel == 1:
        return subida, (0, abs(c - 1) // 2)
    return subida, (nivel - 1, (c - 3**(nivel - 1)) // 2)


def por_estados(t):
    estados = Counter({(0, 1): 1})
    salidas = 0
    for _ in range(t):
        siguientes = Counter()
        for (nivel, c), peso in estados.items():
            if nivel == 0 and c % 2:
                salidas += peso
            for hijo in hijos(nivel, c):
                siguientes[hijo] += peso
        salidas *= 2  # Cada prefijo contado tiene dos prolongaciones.
        estados = siguientes
    return salidas, estados[0, 0]


if __name__ == "__main__":
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("horizontes", nargs="+", type=int)
    for t in argumentos.parse_args().horizontes:
        if t < 0:
            argumentos.error("El horizonte debe ser no negativo.")
        salidas, fusiones = por_residuos(t)
        if (salidas, fusiones) != por_estados(t):
            raise ValueError(f"Los métodos discrepan en t={t}")
        print(t, salidas, fusiones, Fraction(salidas, 2**t))
