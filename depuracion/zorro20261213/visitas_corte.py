"""Contrastar las visitas futuras usando exclusivamente el valor en el corte."""
import argparse
from collections import Counter
from itertools import zip_longest
from pathlib import Path

from control_regreso_total import exigir, hojas
from control_transicion import enteros


def medir(datos, grupos, h):
    cuenta = Counter()
    for fila, grupo in zip_longest(enteros(datos/f"extremos{h}"), enteros(grupos/f"grupos{h}")):
        exigir(fila and grupo and fila[:2] == grupo[:2], (h, fila, grupo))
        v, _, _, _, longitud, _, pasadas, _, _ = fila
        # Se emplea T^(H+1) para la identificación del caso previo sólo como control.
        a = 81*(v//2)+20 if v & 1 else 9*(v//2)+2
        for _ in range(6*h//5):
            a = (3*a+1)//2 if a & 1 else a//2
        b = (3*a+1)//2 if a & 1 else a//2
        previa = a % 36 == 26 or a % 108 == 80
        exigir(b == grupo[2] and ((((3*b+1)//2 if b & 1 else b//2) % 27 == 20) == previa), v)
        marcas = hojas(a)
        n = len(marcas)-int(previa)
        exigir(1 not in marcas and n == longitud-pasadas and n > 0, (h, v, a, n))
        cuenta[n] += 1
        cuenta[0] += int(previa)
    return cuenta


if __name__ == "__main__":
    an = argparse.ArgumentParser()
    an.add_argument("datos", type=Path)
    an.add_argument("grupos", type=Path)
    an.add_argument("inicio", type=int)
    an.add_argument("fin", type=int)
    args = an.parse_args()
    totales = Counter()
    print("h previas una dos tres cuatro cinco")
    for h in range(args.inicio, args.fin+1):
        fila = medir(args.datos, args.grupos, h)
        exigir(max(fila) <= 5, fila)
        print(h, *(fila[i] for i in range(6)), flush=True)
        totales.update(fila)
    print("total", *(totales[i] for i in range(6)))
