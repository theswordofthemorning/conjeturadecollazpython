"""Comprueba con pasos físicos el reparto a profundidad común con una entrada impar."""
import argparse
from collections import Counter


def union(x):
    return x % 9 in (2, 8)


def padres(y):
    par = 2 * y
    while not union(par):
        par *= 2
    impar = (2*y - 1) // 3
    while not union(impar):
        impar *= 2
    return par, impar


def cotejar(y, cifras):
    modulo = 3**cifras
    profundidad = 2 * 3**(cifras - 1)
    con_impar = []
    solo_par = y
    for _ in range(profundidad):
        siguiente, nuevo = padres(solo_par)
        con_impar = [padres(valor)[0] for valor in con_impar]
        con_impar.append(nuevo)
        solo_par = siguiente
    assert len(set(con_impar)) == profundidad
    conteo = Counter(valor % modulo for valor in con_impar)
    assert conteo == {r: 3 for r in range(modulo) if union(r)}
    return profundidad, len(conteo)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--destinos", nargs="+", type=int, required=True)
    parser.add_argument("--cifras", nargs="+", type=int, required=True)
    datos = parser.parse_args()
    if min(datos.cifras) < 2 or any(y <= 0 or not union(y) for y in datos.destinos):
        parser.error("Se requieren al menos dos cifras y destinos positivos en B.")
    for cifras in datos.cifras:
        for y in datos.destinos:
            profundidad, clases = cotejar(y, cifras)
        print(cifras, profundidad, clases, len(datos.destinos))
