"""Verifica las cinco fichas escritas en Lean y sus 6800 elevaciones.

El programa principal fija la longitud y busca el peso. Aquí se fija
el peso y se recorre cada entero elegible sin una tabla de saltos.
"""

import argparse
from collections import Counter
import csv
import gzip
import json
from pathlib import Path
import re
import runpy

AQUI = Path(__file__).resolve().parent
D = runpy.run_path(str(AQUI/"destino.py"))
R = runpy.run_path(str(AQUI/"contraste_retrasos.py"))
exigir = D["exigir"]


def veto(x, L, Z):
    n = 0
    exigir(x <= Z, ("altura", x))
    for k, p, a, b in D["intervalo"](x, Z, L):
        for y in range(a, b+1):
            n += 1
            z = y
            for _ in range(k):
                z = D["T"](z)
                if z < x:
                    break
            exigir(z != Z, ("rival", x, y, p, k))
    return n


def verificar(lote, evidencia, lean):
    with (evidencia/"minimos373.csv").open(newline="") as f:
        padres = {int(s["padre"]) for s in csv.DictReader(f)}
    with (evidencia/"recibo16"/"pendientes.csv").open(newline="") as f:
        pen = {int(s["padre"]) for s in csv.DictReader(f)}
    modulo = 2**16*3**52
    exigir(2**82 < 3**52 < 2**83 and 2**100 < 3*modulo, "cotas")
    umbral = R["borde"](99)
    texto = (lean/"CodexBAvocetasCincoPlantillasConUnSoloParDeRelojes.lean").read_text()
    origenes = {}
    for fila in re.findall(r" => \(([0-9,]+)\)", texto):
        x, y, v, w = map(int, fila.split(","))
        exigir(x > umbral and x%2 == 1, ("borde", x))
        veto(x, 83, (3*x+1)//2)
        origenes[x%9] = (x, (y, v, w))
    exigir(len(origenes) == 5, "fichas de Lean")
    conteos = Counter()
    total = mayor = 0
    with gzip.open(lote, "rt") as s:
        for linea in s:
            caso, r, tipo, pruebas = json.loads(linea)
            exigir((caso, tipo) == ("P"+str(r), "padre") and r in padres, ("caso", r))
            padres.remove(r)
            base, regla, corte = (obs[3] for obs in pruebas)
            x, ys = origenes[r%9]
            a, n = base["a"], int(base["x"])
            exigir(0 <= a < 32768 and n == x+2*3**52*a == r+589824*int(base["t"])
                   and base["resto"] == r%9, ("progresión", r))
            exigir((regla["d"], regla["k"], regla["exp_y"], len(regla["y"])) ==
                   (1, 85, 100, 3), ("regla", r))
            for j, y in enumerate(regla["y"]):
                t = a+32768*j
                X, Y = n+modulo*j, int(y)
                exigir(0 < Y == ys[t%3]+2**85*(t//3) < X, ("semilla", r, j))
                p, q, w = R["afin"](X, 3*modulo, 1)
                z, l, b = R["afin"](Y, 2**100, 85)
                exigir((p, q, w, b) == (z, l, 1, 54), ("igualdad", r, j))
            Z, _, _ = R["afin"](n, modulo, 16)
            exigir(corte == dict(z=str(Z), D=16, U=52, tope=98, pendiente=r in pen), ("corte", r))
            u = veto(n, 98, Z)
            total += u
            mayor = max(mayor, u)
            conteos[r%9] += 1
    exigir(not padres and set(conteos.values()) == {1360}, "alcance")
    print("Cortes", conteos, "socios ensayados", total, "máximo", mayor)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("lote", "evidencia", "lean"):
        p.add_argument("--"+k, type=Path, required=True)
    verificar(**vars(p.parse_args()))
