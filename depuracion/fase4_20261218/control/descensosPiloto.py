"""Descensos del piloto. Contrasta T con la marcha clásica, contando las divisiones."""
from argparse import ArgumentParser
from pathlib import Path
import re


def atajo(n, fecha, techo):
    x = n
    w = 0
    baja = None
    for j in range(1, techo+1):
        w += x%2
        x = x//2 if x%2 == 0 else (3*x+1)//2
        assert (3**w < 2**j) == (w <= 4961*j//7863)
        if baja is None and x < n:
            baja = j, w, x
        if j == fecha and baja is not None:
            return None
        if j > fecha and baja is not None:
            return baja
    raise ValueError((n, techo))


def clasico(n, fecha, techo):
    x = n
    i = w = 0
    while i-w < techo:
        i += 1
        if x%2:
            x = 3*x+1
            w += 1
        else:
            x //= 2
            if x < n:
                return None if i-w <= fecha else (i-w, w, x)
    raise ValueError((n, techo))


def calcular(lista, fecha, techo, funcion):
    pares = {}
    for fila in lista.read_text().splitlines():
        t, ultimo = map(int, fila.split())
        assert 0 <= t < 2**32 and t not in pares and 16 <= ultimo <= fecha
        pares[t] = funcion(212383+589824*t, fecha, techo)
    return {t: resultado for t, resultado in pares.items() if resultado is not None}


def verificar(op):
    for j in range(1, op.techo+1):
        w = 4961*j//7863
        assert 3**w < 2**j < 3**(w+1)
        assert (3*212383+1)**w < 2**j * 212383**w
    d = calcular(op.listas[0], op.fecha, op.techo, atajo)
    assert d == calcular(op.listas[1], op.fecha, op.techo, clasico)
    tabla = [(t, d[t][0]) for t in sorted(d)]
    if op.lean:
        fuente = op.lean.read_text().split("def datos :", 1)[1].split("def prueba", 1)[0]
        pares = re.findall(r"\((\d+),\s*(\d+)\)", fuente)
        assert [(int(t), int(j)) for t, j in pares] == tabla
    print("t,primer_descenso,peso,menor")
    for t, _ in tabla:
        print(t, *d[t], sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--listas", type=Path, nargs=2, required=True)
    p.add_argument("--fecha", type=int, required=True)
    p.add_argument("--techo", type=int, required=True)
    p.add_argument("--lean", type=Path)
    opciones = p.parse_args()
    assert 16 <= opciones.fecha < opciones.techo <= 501
    verificar(opciones)
