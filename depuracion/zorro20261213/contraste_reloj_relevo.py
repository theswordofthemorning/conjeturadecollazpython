"""Contraste de las primeras hojas por la lista orientada y el reloj de pares."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import groupby
from pathlib import Path

from control_regreso_total import exigir
from reloj_terminales import F, recorrido


def leer(ruta):
    with ruta.open() as archivo:
        for linea in archivo:
            h, w, s, v, I, J, K, _, _, d, u, *_ = linea.split()
            yield tuple(map(int, (h, w, s, v, I, J, K, d, u)))


def codigo(t):
    l = t//3 if t % 3 == 0 else (t-1)//6
    return 2*((l-2)//9)+1 if l % 9 == 2 else 2*l


def valor(v):
    return 9*(9*(v//2)+2 if v % 2 else v//2)+2


def llegada(x, tope):
    for j in range(tope+1):
        if x == 1:
            return j
        x = (x + (2*x+1)*(x % 2))//2
    raise ArithmeticError(x)


def revisar(ruta, tope):
    votos = {4: Counter(), 5: Counter()}
    destinos = {}
    lados = 0
    for (h, w, s), grupo in groupby(leer(ruta), key=lambda f: f[:3]):
        H = 6*h//5
        fechas = {}
        inicial = set()
        for _, _, _, v, I, J, K, d, u in grupo:
            lados += 1
            x = valor(v)
            inicial.update(recorrido(x, H)[0])
            hojas = recorrido(x, H+5)[0]
            menores = {codigo(t) for t in hojas if codigo(t) < w}
            exigir(bool(menores) == bool(d), (h, w, v, menores, d))
            if d:
                exigir(u in menores and min(map(codigo, recorrido(x, H+d)[0])) == u, (v, u))
                exigir(min(map(codigo, recorrido(x, H+d-1)[0])) >= w, (v, d))
                if u not in destinos:
                    destinos[u] = llegada(valor(u), tope)
            fechas[v] = d or 6
        exigir(s in inicial and min(map(codigo, inicial)) >= w, (w, s))
        exigir(set(recorrido(F(s)//2, 0)[0]) - inicial, (h, w, s))
        for d, cuenta in votos.items():
            cuenta[fechas[w] <= d, any(t <= d for v, t in fechas.items() if v != w)] += 1
    print("Lados", lados, "destinos distintos", len(destinos),
          "máximo de pasos hasta 1", max(destinos.values(), default=0))
    for d, c in votos.items():
        N = c.total()
        f = c[True, False]+c[True, True]
        g = c[False, True]+c[True, True]
        i = c[True, True]
        print("H+", d, "N F C I C-I hueco", N, f, g, i, g-i, c[False, False],
              "I-FC en fracciones", Fraction(i*N-f*g, N*N))
    for v in (11134, 43418):
        print("Llegada", v, valor(v), llegada(valor(v), tope))


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--lados", type=Path, required=True)
    opciones.add_argument("--tope", type=int, required=True)
    args = opciones.parse_args()
    revisar(args.lados, args.tope)
