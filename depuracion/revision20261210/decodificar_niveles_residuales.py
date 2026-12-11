"""Niveles que se reúnen por identidad de clase a un reloj común."""

from argparse import ArgumentParser
from functools import lru_cache


def firma(sitio, pasos):
    aditivo = impares = 0
    for i in range(pasos):
        aditivo += 2**i
        if sitio % 2:
            impares += 1
            aditivo *= 3
            sitio = (3 * sitio + 1) // 2
        else:
            sitio //= 2
    return aditivo, impares


def conteos_compatibles(pasos, aditivo):
    @lru_cache(maxsize=None)
    def buscar(i, valor):
        if not 2**i - 1 <= valor <= 3 * (3**i - 2**i):
            return frozenset()
        if i == 0:
            return frozenset({0})
        mitad = 2 ** (i - 1)
        conteos = buscar(i - 1, valor - mitad)
        if valor % 3 == 0:
            anteriores = buscar(i - 1, valor // 3 - mitad)
            conteos = conteos.union(n + 1 for n in anteriores)
        return conteos

    return buscar(pasos, aditivo)


def niveles(s, d, pasos):
    if s < 1 or d < 1 or d % 3 == 0 or 3**s * d % 4 != 1 or pasos < 0:
        raise ValueError("Se requiere un umbral residual válido y pasos no negativos")
    sitio = (3 ** (s + 2) * d - 1) // 4
    aditivo, impares = firma(sitio, pasos)
    distancias = []
    for total in sorted(conteos_compatibles(pasos, aditivo)):
        diferencia = total - impares
        if diferencia > 0 and diferencia % 2 == 0:
            distancia = diferencia // 2
            if distancia <= s // 2 + 1:
                distancias.append(distancia)
    return distancias


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for nombre in ("s", "d", "pasos"):
        parser.add_argument(nombre, type=int)
    parametros = parser.parse_args()
    print(niveles(parametros.s, parametros.d, parametros.pasos))
