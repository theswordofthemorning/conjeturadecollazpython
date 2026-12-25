"""Control independiente del retraso 618 y de cada una de las identidades."""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import re
import runpy

AQUI = Path(__file__).resolve().parent
OTRO = runpy.run_path(str(AQUI/"contraste_frontera.py"))


def exigir(prueba, mensaje):
    if not prueba:
        raise ValueError(mensaje)


def tabla(lean):
    archivo = lean/"CodexBAvocetasCincoTritosGobiernanElPasoInverso.lean"
    valores, indice = [int(s, 16) for s in re.findall("0x[0-9a-f]+", archivo.read_text(encoding="utf-8"))]
    h = [(valores >> (4*i))%16 for i in range(81)]
    exigir(max(h) == 10 and indice < 16**243 and valores < 16**81, "tabla")
    for r in range(243):
        if r%3:
            a = (indice >> (4*r))%16
            c = (2**a*r-1)//3
            v, w = OTRO["pasos"](c, a)
            exigir(0 < a <= 6 and v[-1] == r and w[-1] == 1 and c%3, ("a", r))
            exigir(2*a+h[c%81] <= 5+h[r%81], ("coste", r))


def borde(h):
    potencias = [3**k for k in range(h+1)]
    coef = 1
    for i in range(1, h+1):
        n = 2**i
        for m in potencias[:i+1]:
            coef = max(coef, (max(n, m)-1)//abs(n-m))
    return coef*h//3


def afin(n, s, j):
    w = 0
    for _ in range(j):
        exigir(s%2 == 0, "cambio de paridad en la pendiente")
        if n%2:
            n, s = 3*n+1, 3*s
            w += 1
        n //= 2
        s //= 2
    return n, s, w


def verificar(fuente, lote, lean):
    tabla(lean)
    datos = 13, *OTRO["lecturas"](13)
    cotas = {}
    with gzip.open(fuente, "rt", encoding="utf-8") as f:
        for linea in f:
            r, x, j, *_ = json.loads(linea)
            cotas[r] = max(cotas.get(r, (0, 0)), (j, int(x)))
    exigir(len(cotas) == 6800, "cortes")
    H = max(j+618 for j, x in cotas.values())
    exigir(min(x for j, x in cotas.values()) > borde(H), "borde")
    exigir(2**618 < 3**390 < 2**619, "parámetros")
    tiempos = Counter()
    clases = Counter()
    with gzip.open(lote, "rt", encoding="utf-8") as f:
        for i, linea in enumerate(f, 1):
            caso, r, tipo, consultas = json.loads(linea)
            exigir(caso == f"P{r}" and tipo == "padre", ("caso", r))
            j, x = cotas.pop(r)
            h = j+618
            a, b = [obj for _, _, _, obj in consultas]
            exigir(a == dict(corte=str(x), J=j, hasta=h), ("veto", r))
            v, w = OTRO["pasos"](x, j)
            exigir(min(v) == x and all(3**p >= 2**d for d, p in enumerate(w)), ("altura", r))
            exigir(next(OTRO["buscar"](x, v[-1], h, datos), None) is None, ("visita", r, h))
            q, X, Y = (int(b[n]) for n in ("q", "X", "Y"))
            d, k, e = b["d"], b["k"], b["exp_paso_y"]
            exigir((d, b["J"], b["U"], b["V"]) == (1, j, 390, 1026), ("cifras", r))
            exigir(0 <= q < 3**636 and X == x+(2**j)*3**390*q and X%589824 == r, ("X", r))
            exigir(619 < k <= 1618 and e == j-1+k, ("rama", r))
            A, B = 589824*2**(j-16)*3**1024, 2**e
            exigir(0 < B <= A and 0 < Y < X, ("menor", r))
            z, p, n = afin(X, A, d)
            t, u, m = afin(Y, B, k)
            exigir((z, p) == (t, u) and (n, m) == (b["w"], b["p"]) == (1, 1027),
                   ("igualdad identitaria", r))
            tiempos[k] += 1
            clases[j >= 389] += 1
            if i%1000 == 0:
                print("Filas", i, flush=True)
    exigir(not cotas, "faltan familias")
    print("Total", sum(tiempos.values()), "tiempos", min(tiempos), max(tiempos), "plazo 389", clases)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("fuente", "lote", "lean"):
        p.add_argument("--"+k, type=Path, required=True)
    verificar(**vars(p.parse_args()))
