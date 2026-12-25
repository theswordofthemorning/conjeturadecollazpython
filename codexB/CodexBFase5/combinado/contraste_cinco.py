"""Control por longitud variable para cada peso y elevación de las
cinco instrucciones afines. Se parte de las constantes leídas de Lean.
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
P = runpy.run_path(str(AQUI/"contraste_plantillas.py"))
exigir = P["exigir"]
afin = P["R"]["afin"]


def verificar(lote, evidencia, lean):
    with (evidencia/"minimos373.csv").open(newline="") as f:
        padres = {int(s["padre"]) for s in csv.DictReader(f)}
    with (evidencia/"recibo16"/"pendientes.csv").open(newline="") as f:
        pen = {int(s["padre"]) for s in csv.DictReader(f)}
    texto = (lean/"CodexBAvocetasDosReglasYUnaExcepcionQueSeRepite.lean").read_text()
    fichas = {}
    limite = P["R"]["borde"](184)
    for f in re.findall(r" => \(([0-9,]+)\)", texto):
        x, *ys = map(int, f.split(","))
        exigir(limite < x < 2*3**104 and x%2 == 1 and len(ys) == 5, ("origen", f))
        P["veto"](x, 167, (3*x+1)//2)
        fichas[x%9] = (x, ys)
    exigir(len(fichas) == 5, "cinco restos")
    for U in (104, 105, 106):
        exigir((3**U).bit_length()-1 == 2*U-44, ("saltos", U))
    M = 2**16*3**104
    maximo = total = casos = 0
    clases = Counter()
    with gzip.open(lote, "rt") as g:
        for i, linea in enumerate(g, 1):
            caso, r, tipo, obs = json.loads(linea)
            exigir((caso, tipo) == ("P"+str(r), "padre") and r in padres, ("caso", r))
            padres.remove(r)
            a, b, c = (o[3] for o in obs)
            x, ys = fichas[r%9]
            n, q = int(a["x"]), a["a"]
            exigir(a["resto"] == r%9 and 0 < n < M and n == x+2*3**104*q ==
                   r+589824*int(a["t"]), ("residuo", r))
            e = b["e"]
            exigir(0 <= e < 3 and (q+32768*e)%3 == 0, ("excepción", r))
            z = afin(n+e*M, 3*M, 16)[0]
            exigir(b == dict(e=e, z=str(z), D=16, U=105, tope=182, pendiente=r in pen), ("destino", r))
            num = P["veto"](n+e*M, 182, z)
            total += num
            maximo = max(num, maximo)
            restos = []
            exigir(len(c["filas"]) == 5 and c["d"] == 1, ("longitud", r))
            for j, paso, k, semilla in c["filas"]:
                s = q+32768*j
                exigir(0 <= j < paso, ("comienzo", r))
                restos.extend(range(j, 9, paso))
                if j%3 == e:
                    esperado = ys[2+s//3%3]+2**169*(s//9)
                    exigir((paso, k) == (9, 169), ("triple", r, j))
                else:
                    esperado = ys[s%3-1]+2**167*(s//3)
                    exigir((paso, k) == (3, 167), ("simple", r, j))
                X, Y = n+M*j, int(semilla)
                A, B = paso*M, 2**(k+15)
                exigir(0 < Y == esperado < X and 0 < B < A, ("orden", r, j))
                t, v, w = afin(X, A, 1)
                u, d, p = afin(Y, B, k)
                exigir((t, v, w, p) == (u, d, 1, 106+(paso == 9)), ("identidad", r, j))
                casos += 1
            exigir(sorted(restos) == list(range(9)), ("cobertura", r))
            clases[e] += 1
            if i%1000 == 0:
                print("Padres", i, flush=True)
    exigir(not padres and casos == 34000, "extensión")
    print("Excepciones", clases, "candidatos", total, "máximo", maximo, "fórmulas", casos)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("lote", "evidencia", "lean"):
        p.add_argument("--"+k, type=Path, required=True)
    verificar(**vars(p.parse_args()))
