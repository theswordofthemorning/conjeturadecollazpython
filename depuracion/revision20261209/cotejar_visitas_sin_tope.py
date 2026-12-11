"""Contrasta la compresión para funciones finitas y los primeros visitantes por restos."""

import argparse
from fractions import Fraction
from itertools import product

from densidad_primer_paso import clases


def cotejar_imagen(n):
    casos = 0
    for mapa in product(range(n), repeat=n):
        for mascara in range(1, 2**n):
            intervalo = {i for i in range(n) if mascara >> i & 1}
            imagen = intervalo.copy()
            for largo in range(1, n + 2):
                imagen = {mapa[i] for i in imagen}
                actuales = imagen.copy()
                visitados = set()
                while actuales - visitados:
                    visitados.update(actuales)
                    actuales = {mapa[i] for i in actuales}
                assert len(visitados & intervalo) <= (largo + 1) * len(imagen)
                casos += 1
    return casos


def cotejar_clases(impares):
    # Construye cada camino con el reloj hacia delante desde su semilla binaria.
    modulo = 3**impares
    cubiertas = set()
    for largo in range(1, (modulo // 3).bit_length()):
        for x in range(2**largo):
            y, s = x, 0
            for _ in range(largo):
                s += y % 2
                y = (3*y + 1)//2 if y % 2 else y//2
            if s <= impares and 3**s > 3 * 2**largo:
                cubiertas.update(range(y % 3**s, modulo, 3**s))
    por_clase = set()
    for s, restos in enumerate(clases(impares)):
        for r in restos:
            por_clase.update(range(r, modulo, 3**s))
    assert {r for r in cubiertas if r % 9 == 1} == por_clase
    return len(por_clase)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--orden", required=True, type=int)
    parser.add_argument("--impares", required=True, type=int)
    args = parser.parse_args()
    if args.orden < 1 or args.impares < 2:
        parser.error("Se requieren orden positivo y al menos dos impares.")
    q = Fraction(981, 1000)
    assert max(Fraction(27, 32), Fraction(3125, 3456)) < q**5
    assert 6*q**100 < 1
    print("Casos finitos de imagen y reloj:", sum(cotejar_imagen(n) for n in range(1, args.orden+1)))
    print("Clases del primer sitio, cotejo directo:", cotejar_clases(args.impares), "sobre", 3**(args.impares-2))
