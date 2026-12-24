"""Regenera las uniones de fases y coteja los cortes con el recorrido directo.

Cada lista empieza con el tramo de largo uno. El índice cero selecciona
el último tramo añadido. Se lee sólo la lista literal del módulo de R2018.
"""

import argparse
import csv
import re
from pathlib import Path


UNIDAD = 10**30


def unir(izquierda, derecha):
    a, b, c, s, t = izquierda
    d, e, f, u, v = derecha
    if 3*a*f <= UNIDAD**2:
        raise ArithmeticError("No está certificado el interior")
    if 3*a*d > UNIDAD**2:
        factor = 1
    elif 3*b*e <= UNIDAD**2:
        factor = 3
    else:
        raise ArithmeticError("No está certificado el extremo")
    return (factor*(a*d//UNIDAD), factor*(b*e//UNIDAD+1), min(c, a*f//UNIDAD),
            s+a*u//UNIDAD, t+b*v//UNIDAD+1)


def preparar(h):
    if h < 1:
        raise ValueError(h)
    fases = {1: (2*UNIDAD//3, 2*UNIDAD//3+1, UNIDAD, UNIDAD, UNIDAD)}
    origenes = {}
    pares = []
    a = b = 1
    while a+b <= h:
        pares.append((b, a))
        valor = unir(fases[b], fases[a])
        fases[a+b] = valor
        origenes[a+b] = (b, a)
        if 2*valor[1] < UNIDAD:
            a += b
        elif 2*valor[0] >= UNIDAD:
            b += a
        else:
            raise ArithmeticError("No está decidido el medio")
    pares.append((b, a))
    pila = [1]
    codigo = []

    def fabricar(n):
        if n in pila:
            return
        if n in origenes:
            i, j = origenes[n]
        else:
            i = next(x for x, y in pares if x < n <= x+y)
            j = n-i
        fabricar(i)
        fabricar(j)
        fases[n] = unir(fases[i], fases[j])
        codigo.append((pila.index(i), pila.index(j)))
        pila.insert(0, n)

    fabricar(h)
    return fases[h], codigo


def comprueba(archivo, fuente):
    with archivo.open(encoding="utf-8", newline="") as entrada:
        casos = list(csv.DictReader(entrada))
    texto = fuente.read_text(encoding="utf-8")
    nombres = {24580: "corta", 12000004: "larga"}
    for fila in casos:
        j, h, _, dec, a, b, s, t, margen, exceso = map(int, fila.values())
        (p, q, _, r, z), codigo = preparar(h)
        meta = (8*j+3)*UNIDAD
        if 10**dec != UNIDAD or not (3*z < meta <= 3*(r+p)):
            raise ArithmeticError(("frontera", j, h))
        if margen != meta-3*t or exceso != 3*(s+a)-meta or min(margen, exceso) < 0:
            raise ArithmeticError(("recorrido", j, h))
        if max(p, a) > min(q, b) or max(r, s) > min(z, t):
            raise ArithmeticError(("intervalos incompatibles", j, h))
        if j in nombres:
            parte = texto.split("def "+nombres.pop(j)+" : List", 1)[1].split("]", 1)[0]
            literal = [(int(x), int(y)) for x, y in re.findall(r"\((\d+),(\d+)\)", parte)]
            if literal != codigo:
                raise ArithmeticError(("lista distinta", j, h))
        print(f"j={j} H={h} uniones={len(codigo)}")
    if nombres:
        raise ArithmeticError(("faltan las filas de Lean", nombres))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--censo", type=Path, required=True)
    parser.add_argument("--lean", type=Path, required=True)
    args = parser.parse_args()
    comprueba(args.censo, args.lean)


if __name__ == "__main__":
    main()
