"""Censo exacto de identidades entre cimas, a reloj fijo desde las cimas."""
import argparse
from collections import Counter


def imagen_y_peso(valor, reloj):
    impares = 0
    for _ in range(reloj):
        if valor % 2:
            valor = (3 * valor + 1) // 2
            impares += 1
        else:
            valor //= 2
    return valor, impares


def histograma(reloj):
    modulo = 2**reloj
    maximos = {}
    for base in range(1, modulo, 2):
        cofactor = 3**reloj * base
        imagen, peso = imagen_y_peso(cofactor - 1, reloj)
        salto = 0
        for distancia in range(1, reloj):
            cofactor //= 3
            otra, impares = imagen_y_peso(cofactor - 1, reloj)
            if otra == imagen and impares == peso + distancia:
                salto = distancia
        maximos[(3**reloj * base) % modulo] = salto
    for cofactor, salto in maximos.items():
        if cofactor % 4 == 3:
            assert salto % 2 == 0
            assert maximos[(3 * cofactor) % modulo] == salto + 1
    return sorted(Counter(maximos.values()).items())


def clases_del_primer_salto(reloj):
    clases = []
    for menor in range(2**reloj):
        sitio, impares = imagen_y_peso(menor, reloj)
        otro, peso = imagen_y_peso(9 * menor + 2, reloj)
        if otro == sitio and impares == peso + 2:
            clases.append(menor)
    return clases


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--relojes", nargs="+", required=True, type=int)
    parametros = parser.parse_args()
    for reloj in parametros.relojes:
        if reloj < 2:
            parser.error("El reloj desde las cimas debe ser al menos dos.")
        print(reloj, histograma(reloj))
        clases = clases_del_primer_salto(reloj - 2)
        print("Salto de una pareja, clases:", len(clases), "primeras:", clases[:8])
