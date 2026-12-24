"""Avocetas. Cotas por filas y columnas distintas para dos sentidos de lectura.

Lee las fechas de CodexBAvocetasEnlaces.cpp (uint16 nativo, extremo incluido).
Las cifras no llevan ceros iniciales. Los sufijos sí pueden comenzar por cero.
"""

import argparse
import csv
import sys
from pathlib import Path

import numpy as np


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def comprueba(fechas, tabla):
    # La tabla externa proviene del censo de cierres con otro algoritmo.
    exige(tuple(fechas[:3]) == (0, 65535, 0), "cabecera")
    histograma = np.bincount(fechas[2:])
    suma = len(fechas)-2
    with tabla.open(encoding="ascii") as f:
        for d, fila in enumerate(csv.DictReader(f)):
            if d < len(histograma):
                suma -= int(histograma[d])
            exige(int(fila["d"]) == d and int(fila["esperan"]) == suma, d, suma)
    exige(suma == 0, "faltan fechas")
    print(f"Coinciden {d+1} cortes para L={len(fechas)-1}", file=sys.stderr)


def literal(fechas, L):
    anteriores = {1, 2}
    for n in range(2, L+1):
        x = n
        camino = set()
        while x not in anteriores:
            exige(x not in camino and len(camino) < 65535, n, x)
            camino.add(x)
            x = x//2 if not x%2 else x + (x+1)//2
        exige(len(camino) == fechas[n], "primera visita", n)
        anteriores.update(camino)


def distintas(a):
    # Se comparan todos los bits. Los de relleno al final son cero.
    bloques = np.ascontiguousarray(np.packbits(a, axis=1))
    return len(np.unique(bloques.view(np.dtype(f"V{bloques.shape[1]}"))))


def cuenta(fechas, b, l, k, d, contraste):
    N = b**l
    R = b**k
    Q = b**(l-k)
    # En n=R*x+r se omite la fila x=0 para que todas las cifras de r
    # cuenten como sufijo y el prefijo sea una representación positiva.
    a = (fechas[R:N] > d).reshape(Q-1, R)
    filas, columnas = distintas(a), distintas(a.T)
    ganan = int(np.count_nonzero(a))
    if contraste:
        alto = {tuple(int(fechas[R*x+r]) > d for r in range(R)) for x in range(1, Q)}
        bajo = {tuple(int(fechas[R*x+r]) > d for x in range(1, Q)) for r in range(R)}
        exige(filas == len(alto) and columnas == len(bajo), b, l, k, d)
        exige(ganan == sum(int(t) > d for t in fechas[R:N]), "total")
    return b, l, k, d, R, N-1, Q-1, R, ganan, filas, columnas


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fechas", required=True, type=Path)
    p.add_argument("--tabla", required=True, type=Path)
    p.add_argument("--serie", required=True, action="append", type=int, nargs=3,
                   metavar=("BASE", "LARGO", "BLOQUE"))
    p.add_argument("--cortes", type=int, nargs="+", required=True)
    p.add_argument("--literal", type=int, default=0)
    a = p.parse_args()
    exige(a.fechas.stat().st_size%2 == 0 and a.fechas.stat().st_size >= 6, "tamaño")
    fechas = np.memmap(a.fechas, dtype=np.uint16, mode="r")
    comprueba(fechas, a.tabla)
    exige(0 <= a.literal < len(fechas), "límite del contraste")
    literal(fechas, a.literal)
    exige(all(0 < d < 65535 for d in a.cortes), "cortes")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow(("base", "largo", "sufijo", "d", "desde", "hasta", "filas", "columnas",
                     "ganan", "estados_desde_arriba", "estados_desde_unidades"))
    for b, l, k in a.serie:
        exige(1 < b and 1 <= k < l < len(fechas).bit_length() and b**l <= len(fechas), b, l, k)
        for j in sorted({k, l-k}):
            for d in a.cortes:
                writer.writerow(cuenta(fechas, b, l, j, d, b**l-1 <= a.literal))
            sys.stdout.flush()


if __name__ == "__main__":
    main()
