"""Detectar la necesidad de un tercero por todas las incidencias de la componente."""
import argparse
from pathlib import Path

from control_persistencia import elegido, fin, paso, valor
from control_regreso_total import exigir
from control_transicion import enteros


def bajar(a, palabra=""):
    hijos = []
    if a % 2 == 0:
        hijos.append((a//2, "P"))
    if a > 1 and a % 4 == 1:
        hijos.append(((3*a+1)//4, "D"))
    if a % 3 == 2:
        hijos.append(((2*a-1)//3, "R"))
    if a > 1 and a % 2 and fin(a) % 4 == 1:
        hijos.append((a//2, "V"))
    if not hijos:
        yield a, palabra
    for b, letra in hijos:
        yield from bajar(b, palabra+letra)


def iterar(v, i):
    a = valor(v)
    for _ in range(i):
        a = paso(a)
    return a


def inspeccionar(d, cortes):
    for h, w, p, j, k in [(18, 718983, 757447, 2, 3), (20, 2884295, 3038599, 3, 4),
                           (21, 7283691, 3836677, 1, 4)]:
        H = 6*h//5
        inicial = {m: (s, v, total) for s, v, m, total, *_ in enteros(cortes/f"base{h}")}
        s, u, total = inicial[w]
        exigir((u, total) == (w, 1) and inicial[p][1] in (-1, p), w)
        exigir(inicial[p][1] == -1 or inicial[p][1] > w, p)
        inciden = []
        for v, m, *fila in enteros(d/f"lados{h}_5"):
            con = dict(zip(fila[::2], fila[1::2]))
            if m == w or 2*w in con:
                fecha = min(con.values()) if m == w else con[2*w]
                inciden.append((v, fecha, con.get(0)))
        exigir(sorted(inciden) == sorted([(w, k, k), (p, j, j)]), inciden)
        base = set()
        for v, m, *fila in enteros(d/f"hojas{h}_5"):
            if v == p:
                for a, b, i in zip(fila[::3], fila[1::3], fila[2::3]):
                    if b == 0 and i == j:
                        base.add(a)
        c = 2*fin(s)//3-1
        z = iterar(p, H+j)
        rutas = dict(bajar(z))
        exigir(s in rutas and base and base <= rutas.keys(), p)
        actual = iterar(w, H+k)
        exigir(actual == c or (actual == 2*c+1 and fin(actual) % 4 == 1), (w, c))
        print("incidencias", h, w, s, p, inicial[p], j, k, c, inciden)
        print("rutas", h, z, *sorted(rutas.items()))
        if h == 21:
            exigir(not elegido(p) and inicial[p][1] == -1, p)
            exigir(iterar(5913121, 4) == 44902759 and 44902759 in base, base)
            exigir((44902759, "VDDVPDPDDPD") in bajar(z), z)
            exigir((s, "VDDVPDPRR") in bajar(z), s)
            print("cruce", 5913121, valor(5913121), 4, 44902759)


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("datos", type=Path)
    analizador.add_argument("cortes", type=Path)
    opciones = analizador.parse_args()
    inspeccionar(opciones.datos, opciones.cortes)
