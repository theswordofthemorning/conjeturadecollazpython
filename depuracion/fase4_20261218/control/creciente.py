"""Precisión ternaria creciente con las entradas impares físicas de T."""
from argparse import ArgumentParser
from collections import Counter
import csv
from fractions import Fraction
from functools import lru_cache
from pathlib import Path


@lru_cache(None)
def precio(c, d):
    p = Fraction(1)
    if not d or not c%3:
        return p
    # Deshacer h-1 pares y un impar. Quedan a lo sumo d-1 impares.
    h = 1
    while 2**(h+d-1) < 3**d:
        a = (c << h)-1
        if a%3 == 0:
            p = max(p, Fraction(3, 2**h)*precio(a//3%3**(d-1), d-1))
        h += 1
    return p


@lru_cache(None)
def coste(c, s, d):
    if s:
        return max(precio(c, d), precio(3*c+c%3, d+1)/3)
    return max(precio(c, d), 3*precio(c//3, d-1))


def pasa(j, w, c, s, d):
    p = coste(c, s, d)
    return p.numerator*2**j <= p.denominator*3**w


def hijos(w, c, s, d, D):
    for letra in range(2):
        b, signo = (s, letra) if c%3 == 1 else (letra, s)
        e = min(D, d+b)
        m = 3**e
        x = 3*c+1 if b else c
        if x%2:
            x += m
        yield w+b, x//2%m, signo, e


def inicio(fichero):
    with fichero.open() as f:
        for a in csv.DictReader(f):
            w, c, s, n = (int(a[k]) for k in ("w", "c", "s", "masa"))
            if n and pasa(30, w, c, s, 6):
                yield (w,c,s,6), n


def calcular(fichero, fin, D, detalle=False):
    tabla = Counter(dict(inicio(fichero)))
    for j in range(31, fin+1):
        nueva = Counter()
        for (w,c,s,d),n in tabla.items():
            for estado in hijos(w, c, s, d, D):
                if pasa(j, *estado):
                    nueva[estado] += n
        tabla = nueva
        if detalle:
            print(j, len(tabla), sum(tabla.values()))
    return tabla


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tabla", required=True, type=Path)
    p.add_argument("--base", required=True, type=Path)
    p.add_argument("--fin", required=True, type=int)
    p.add_argument("--maximos", required=True, nargs="+", type=int)
    o = p.parse_args()
    if not 30 <= o.fin <= 52 or min(o.maximos)<6 or max(o.maximos)>10:
        p.error("Corte entre 30 y 52 y precisión máxima entre 6 y 10")
    with o.base.open() as f:
        base = next(r for r in csv.DictReader(f) if int(r["j"]) == o.fin)
    for D in o.maximos:
        tabla = calcular(o.tabla, o.fin, D)
        n = sum(tabla.values())
        delta = int(base["resto"])-n
        assert delta>=0 and (D>6 or not delta)
        print("D", D, "estados", len(tabla), "masa", n, "reducción", delta, "de", base["resto"])
