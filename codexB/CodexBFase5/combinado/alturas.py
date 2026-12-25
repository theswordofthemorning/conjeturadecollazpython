"""Última fecha sin victoria de precio antes de la primera esquina real.

Cálculo local para R2132. La ausencia a todos los tiempos del
visitante usa además la hipótesis externa Record x 722.
"""

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path


def T(n):
    return n//2 if n%2 == 0 else (3*n+1)//2


def exigir(ok, nota):
    if not ok:
        raise ValueError(nota)


def carrera(x, h):
    Z, W = x, 0
    for _ in range(h):
        W += Z%2
        Z = T(Z)
    return Z, W


def vecinos(x, J):
    z, w = carrera(x, J)
    ultimo = ((z << J)-1)//(3**w)
    exigir(ultimo-x <= J//3, ("altura", x))
    plazos = []
    for y in range(x, ultimo+1):
        a = y
        for i in range(1, 722):
            a = T(a)
            if a < x:
                plazos.append(i)
                break
        else:
            raise ValueError(("no baja", x, y))
    return dict(J=J, z=str(z), w=w, plazos=plazos)


def generar(esquinas, salida):
    hist, ancho, vecinos_totales = Counter(), Counter(), 0
    maximo = 0
    with gzip.open(esquinas, "rt") as f, salida.open("xb") as s:
        with gzip.GzipFile(filename="", fileobj=s, mode="wb", mtime=0, compresslevel=6) as g:
            for linea in f:
                r, x, es, *_ = json.loads(linea)
                H, k, y, w, p = es[0]
                z, n = carrera(x, H)
                t, m = carrera(y, k)
                exigir((t, w, m) == (z, n, p) and 0 < y < x, ("cita", r))
                exigir((3**w << k) <= (3**p << H), ("precio", r))
                dato = dict(x=x, H=H, k=k, y=y, w=w, p=p)
                if H == 0:
                    estado = "inmediato"
                    c = dict(plazos=[])
                else:
                    c = vecinos(x, H-1)
                    estado = "hasta16" if H <= 16 else "despues16"
                    ancho[len(c["plazos"])] += 1
                    maximo = max([maximo]+c["plazos"])
                    vecinos_totales += len(c["plazos"])
                hist[estado] += 1
                obs = [[2, "primer_precio", "positivo", dato], [5, "vecinos", estado, c]]
                g.write((json.dumps(["P"+str(r), r, "padre", obs], separators=(",", ":"))+"\n").encode())
    exigir(sum(hist.values()) == 6800, "faltan casos")
    print("Primera fecha", hist, "anchos", ancho)
    print("Vecinos", vecinos_totales, "plazo mayor", maximo)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--esquinas", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    generar(**vars(p.parse_args()))
