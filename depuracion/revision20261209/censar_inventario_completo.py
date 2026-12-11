"""Reúne el inventario original y el encuentro desde cualquier entero menor."""

import argparse
from collections import Counter

from censar_encuentros_menores import barrera, contar, mejores_palabras
from cotejar_brecha import paso
from criba_predecesoras import construir


def inventario(plazo, presupuestos):
    modulo, testigos, posibles = construir(9)
    assert posibles == set(testigos) and len(posibles) == 9145
    vivos = set(range(modulo)) - posibles
    assert all(r % 3 != 2 for r in vivos)
    if 7 in presupuestos and plazo >= 1:
        mejores, _ = mejores_palabras(7)
        clases = set()
        for m in range(1, 2*modulo, 2):
            if m % modulo not in vivos:
                continue
            y = paso(m)
            h, j, aditivo = mejores[y % 3**7]
            a, resto = divmod(2**j*y-aditivo, 3**h)
            assert resto == 0
            if a < m:
                z = a
                for _ in range(j):
                    z = paso(z)
                assert z == y and h == 7 and j == 10
                clases.add(m)
        assert clases == {m for m in range(1, 2*modulo, 2) if m%1458 in (273,1321)}
        print("Paso uno, siete impares: 54 clases módulo 39366; restos 273 y 1321 módulo 1458.")
    descenso = barrera(plazo)
    for b in presupuestos:
        inicio = Counter(r % 3**b for r in vivos)
        totales = contar(b, plazo, inicio)
        if b == 1:
            multiplos = contar(b, plazo)
            assert totales == [len(vivos)*n for n in multiplos]
        for j in sorted({1, 6, 32, 37, plazo}):
            if j <= plazo:
                anteriores = len(vivos)*descenso[j]
                print("b", b, "t", j, "antes", anteriores, "nuevas", anteriores-totales[j],
                      "sobreviven", totales[j], "módulo", modulo*2**j)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--impares", required=True, type=int, nargs="+")
    opciones.add_argument("--plazo", required=True, type=int)
    args = opciones.parse_args()
    if not 0 <= args.plazo <= 37 or not all(1 <= b <= 7 for b in args.impares):
        opciones.error("El censo con los encuentros triangulares y sin bordes cubre t≤37 y 1≤b≤7.")
    inventario(args.plazo, args.impares)
