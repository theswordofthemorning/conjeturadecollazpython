"""Condiciones necesarias para ser el máximo 20 módulo 27 de un ciclo."""
import argparse

from control_cierre_techo import valor
from control_regreso_total import exigir, paso


def admite(n, x):
    F = valor(x)
    return (F <= 36*n+27
            or F % 36 == 9 and F <= 54*n+41
            or F % 108 == 81 and F <= 108*n+81
            or x % 54 == 40 and x <= 54*n+40)


def controlar(hasta, fechas):
    pares = 0
    for x in range(1, 108*hasta+81):
        y = paso(paso(x))
        if y % 27 == 20 and y//27 <= hasta:
            k = y//27
            exigir(x in (36*k+26, 108*k+80), (x, y))
            pares += 1
            if k:
                exigir(not admite(k-1, x), (k, x))
            exigir(admite(k, x), (k, x))
    exigir(pares == 2*(hasta+1), (pares, hasta))
    print("Antecedentes a dos pasos", pares, "para", hasta+1, "marcas")
    resultados = {j: [0]*5 for j in sorted(set(fechas))}
    ultimo = max(fechas)
    for n in range(hasta+1):
        z = x = 27*n+20
        alto = otra = regla = fin = False
        for j in range(ultimo+1):
            alto |= x > 4*z
            otra |= x > z and x % 27 == 20
            regla |= not admite(n, x)
            fin |= x == 1
            exigir((not alto and not otra) or regla, (j, n, x))
            if j in resultados:
                for i, condicion in enumerate((alto, otra, regla, fin, regla or fin)):
                    resultados[j][i] += condicion
            x = paso(x)
    print("fecha, supera 4z, marca mayor, incumple regla, llega a 1, regla o llegada")
    for j, fila in resultados.items():
        print(j, *fila)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--fechas", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if args.hasta < 0 or min(args.fechas) < 0:
        parser.error("Los parámetros deben ser no negativos")
    controlar(args.hasta, args.fechas)


if __name__ == "__main__":
    main()
