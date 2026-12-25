"""Verificación por intervalos de socios y elevación directa de pendientes.

Comprueba también las otras 1784 entradas del segundo ejemplo para
distinguir el papel de la pertenencia a los padres.
"""

import argparse
from collections import Counter
import csv
import gzip
import json
from pathlib import Path
import runpy

AQUI = Path(__file__).resolve().parent
F = runpy.run_path(str(AQUI/"contraste_frontera.py"))
R = runpy.run_path(str(AQUI/"contraste_retrasos.py"))
exigir = F["exige"]


def verificar(lote, evidencia):
    with (evidencia/"minimos373.csv").open(newline="") as f:
        padres = {int(t["padre"]) for t in csv.DictReader(f)}
    with (evidencia/"recibo16"/"pendientes.csv").open(newline="") as f:
        pen = {int(t["padre"]) for t in csv.DictReader(f)}
    datos = 13, *F["lecturas"](13)
    borde = R["borde"](53)
    entradas = {}
    with gzip.open(lote, "rt") as g:
        for linea in g:
            caso, r, tipo, obs = json.loads(linea)
            exigir(caso == "P"+str(r) and tipo == "padre" and r not in entradas, ("caso", r))
            entradas[r] = [s[3] for s in obs]
    hist = Counter()
    for D, U, d, k, base, m, semillas in (
        (23, 11, 23, 42, 1247745374875, 1, (1230951181979, 2696966685679, 4162982189383)),
        (16, 23, 5, 43, 2964864607611, 2048, (2885589757595, 5817620764999, 8749651772399)),
    ):
        for a in range(m):
            x = base+2**d*3**U*a
            r = x%589824
            v, w = F["pasos"](x, D)
            h = D+k-d-2
            exigir(2**(h-D) < 3**U < 2**(h+1-D) and x > borde, ("cota", r))
            rival = v[D] < x or next(F["buscar"](x, v[D], h, datos), None) is not None
            exigir((r in padres) == (not rival), ("selección", a, r))
            hist[d, rival] += 1
            if rival:
                continue
            b, f = entradas.pop(r)
            exigir((a, x, D, U, d, k, k+D-d) == tuple(
                b[n] for n in ("a", "x", "D", "U", "d", "k", "exp_y")), ("origen", r))
            exigir((v[D], h, k-d, r in pen) == tuple(
                f[n] for n in ("destino", "tope", "retraso", "pendiente")), ("corte", r))
            A, B = 3**(U+1)*2**D, 2**b["exp_y"]
            exigir(0 < B < A and len(b["y"]) == len(b["fechas"]) == 3, ("paso", r))
            for i in range(3):
                t = a+m*i
                X, Y = x+(A//3)*i, semillas[t%3]+2**k*(t//3)
                exigir(0 < Y == b["y"][i] < X, ("socio", r, i))
                P, Q = R["afin"](X, A, d), R["afin"](Y, B, k)
                exigir(P[:2] == Q[:2] and Q[2]-P[2] == U+1, ("igualdad", r, i))
                vx, vy = F["pasos"](X, d)[0], F["pasos"](Y, k)[0]
                j = next(j for j in range(d+1) if vx[j] == vy[j+k-d])
                exigir(j == b["fechas"][i], ("primer contacto", r, i))
    exigir(not entradas and sum(hist.values()) == 2049, "casos ajenos")
    print("Cortes por intervalos según fecha y presencia de rival", hist)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lote", type=Path, required=True)
    p.add_argument("--evidencia", type=Path, required=True)
    verificar(**vars(p.parse_args()))
