"""Reuniones ordenadas de T, leídas hacia atrás desde la primera llegada.

Se recorren todos los intervalos de fase y todas las distancias positivas
a la vez. Se limita el exceso de impares del vecino en cada prefijo y se
aborta si se agota la profundidad sin terminar el árbol. No hay muestreo.
"""

import argparse
import csv
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


def informe(altura, pasos):
    if altura < 1 or pasos < 1:
        raise ValueError((altura, pasos))
    # La fase actual pertenece a [l/p,u/p). En el corte 3/2 se vuelve
    # por una impar. Cada palabra hacia atrás produce un único intervalo.
    @lru_cache(maxsize=None)
    def ramas(p, l, u):
        hijos = []
        if 2*l < 3*p:
            hijos.append((0, p, 2*l, min(2*u, 3*p)))
        if 3*p < 2*u:
            hijos.append((1, 3*p, max(2*l, 3*p), 2*u))
        return hijos

    topes = [3**i for i in range(altura+1)]
    # p,l,u, potencia q, distancia d, profundidad, q máxima
    pendientes = [(1, 1, 3, 1, 0, 0, 1)]
    cuentas = {q: [0]*(pasos+1) for q in topes}
    casos = {q: [] for q in topes}

    def guardar(p, l, u, q, d, i, mayor):
        if i > pasos:
            raise ArithmeticError(("árbol pendiente", i, q, d))
        mayor = max(mayor, q)
        cuentas[mayor][i] += 1
        if q == 1 and 2*l < 3*p:
            casos[mayor].append((i, d, Fraction(l, p), min(Fraction(u, p), Fraction(3, 2))))
        pendientes.append((p, l, u, q, d, i, mayor))

    while pendientes:
        p, l, u, q, d, i, mayor = pendientes.pop()
        for a, r, x, y in ramas(p, l, u):
            w = 3*q if a else q
            s = 2*d+a*q
            # Vecino par. Un cero en la distancia daría una llegada anterior.
            if w <= topes[-1] and s > 0:
                guardar(r, x, y, w, s, i+1, mayor)
            # Vecino impar. Ambas divisiones deben ser exactas.
            if w % 3 == 0 and s % 3 == 1 and s > 1:
                guardar(r, x, y, w//3, (s-1)//3, i+1, mayor)

    total = [0]*(pasos+1)
    hallados = []
    for h, q in enumerate(topes):
        total = [a+b for a, b in zip(total, cuentas[q])]
        hallados.extend(casos[q])
        fondo = max((i for i, v in enumerate(total) if v), default=0)
        yield (h, sum(total), fondo, max(total), len(hallados),
               " ".join(f"{j}@{i} [{a},{b})" for i, j, a, b in sorted(hallados)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exceso", type=int, required=True)
    parser.add_argument("--pasos", type=int, required=True)
    parser.add_argument("--salida", type=Path, required=True)
    args = parser.parse_args()
    filas = list(informe(args.exceso, args.pasos))
    with args.salida.open("w", encoding="utf-8", newline="") as destino:
        tabla = csv.writer(destino, lineterminator="\n")
        tabla.writerow(("exceso", "estados_sin_raiz", "nivel_maximo", "ancho_maximo",
                        "encuentros", "distancia_fecha_fase"))
        tabla.writerows(filas)


if __name__ == "__main__":
    main()
