"""Cinco plantillas para los 6800 padres. Se conservan los orígenes de
la búsqueda para no depender del orden de descubrimiento. Un control
por intervalos verifica la ausencia a fecha dieciséis en cada caso.
"""

import argparse
from collections import Counter
import csv
import gzip
import json
from pathlib import Path
from random import Random
import runpy

AQUI = Path(__file__).resolve().parent
EJEMPLOS = runpy.run_path(str(AQUI/"ternas.py"))["EJEMPLOS"]
F = runpy.run_path(str(AQUI/"contraste_frontera.py"))
exigir = F["exige"]
ORIGENES = {
    # resto módulo nueve, longitud de la terna y desplazamiento
    0: (41, 1844133436003),
    1: (41, 5174165767523),
    3: (42, 563779153639),
    6: (42, 3321505750375),
    7: (42, 3563146200084),
}
PASO = 2*3**52


def ampliar(h, t):
    _, p, c, z, *_ = EJEMPLOS[h-41]
    Z, W = F["pasos"](z+3**p*t, 84-h)
    exigir(0 <= t < 2**(84-h) and p+W[-1] == 53, ("sufijo", h, t))
    if Z[-1]%3 != 2:
        return None
    x = (2*Z[-1]-1)//3
    centro = c+(t << h)
    ys = []
    for r in range(3):
        A = centro+(r << 84)
        Y = (2*next(v for v in (A, A+2, A+4) if v%3 == 2)-1)//3
        v, w = F["pasos"](Y, 85)
        exigir((v[-1], w[-1]) == (Z[-1]+3**53*r, 54), ("precio", h, t, r))
        if Y >= x+PASO*r:
            return None
        ys.append(Y)
    return x, ys


def indice(r, x):
    exigir((r-x)%18 == 0, ("resto", r))
    return ((r-x)//18)*pow(3**50, -1, 32768) % 32768


def ausente(n, D, datos):
    v, w = F["pasos"](n, D)
    return v[-1] >= n and next(F["buscar"](n, v[-1], D+82, datos), None) is None


def buscar(padres, datos, intentos):
    """Exploración opcional por palabras con peso prescrito, sin pretensión de completitud."""
    azar = Random(0)
    vistas = {}
    for i in range(intentos):
        h, p, c, z, *_ = EJEMPLOS[i%2]
        b = 53-p
        pares = 84-h-b
        if i < 80:
            m = (i//2)%10
            bits = [1]*(b-m)+[0]*pares+[1]*m
        else:
            bits = [0]*pares+[1]*b
            azar.shuffle(bits)
        t = 0
        for j, impar in enumerate(bits):
            if z%2 != impar:
                z += 3**p
                t += 2**j
            if impar:
                p += 1
                z = (3*z+1)//2
            else:
                z //= 2
        par = ampliar(h, t)
        if not par:
            continue
        x, ys = par
        u = x%9
        if u in vistas or u not in ORIGENES or not ausente(x, 1, datos):
            continue
        if all(ausente(x+PASO*indice(r, x), 16, datos) for r in padres if r%9 == u):
            vistas[u] = h, t
            print("Ensayo", i, "resto", u, h, t, flush=True)
            if len(vistas) == 5:
                break
    return vistas


def generar(padres, pendientes, salida, intentos):
    lista = sorted(int(s.split()[0]) for s in padres.read_text().splitlines())
    with pendientes.open(newline="") as f:
        pen = {int(s["padre"]) for s in csv.DictReader(f)}
    datos = 13, *F["lecturas"](13)
    if intentos:
        exigir(buscar(lista, datos, intentos) == ORIGENES, "búsqueda incompleta o distinta")
    exigir(len(set(lista)) == 6800 and len(pen) == 446, "catálogos")
    cinco = {u: ampliar(h, t) for u, (h, t) in ORIGENES.items()}
    for u, (x, ys) in cinco.items():
        exigir(u == x%9 and ausente(x, 1, datos), ("corte de uno", u))
    resumen = Counter()
    with salida.open("xb") as s:
        with gzip.GzipFile(mode="wb", filename="", fileobj=s, mtime=0, compresslevel=6) as f:
            for r in lista:
                x, ys = cinco[r%9]
                a = indice(r, x)
                X = x+PASO*a
                exigir(X%589824 == r and ausente(X, 16, datos), ("visita", r))
                origen = dict(resto=r%9, a=a, x=str(X), t=str((X-r)//589824))
                socios = []
                for j in range(3):
                    n = a+32768*j
                    Y = ys[n%3]+((n//3) << 85)
                    exigir(Y < X+2**16*3**52*j, ("socio", r, j))
                    socios.append(str(Y))
                regla = dict(d=1, k=85, exp_y=100, y=socios)
                veto = dict(z=str(F["pasos"](X, 16)[0][16]), D=16, U=52, tope=98, pendiente=r in pen)
                medidas = [[1, "plantilla", "elevada", origen],
                           [14, "tres_en_uno", "exacto", regla],
                           [13, "corte98", "sin_visita", veto]]
                f.write((json.dumps(["P"+str(r), r, "padre", medidas], separators=(",", ":"))+"\n").encode())
                resumen[r%9, r in pen] += 1
    print("Por resto y pertenencia a los 446", resumen)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("padres", "pendientes", "salida"):
        p.add_argument("--"+k, type=Path, required=True)
    p.add_argument("--intentos", type=int, default=0, help="3342 para repetir la búsqueda aleatoria")
    generar(**vars(p.parse_args()))
