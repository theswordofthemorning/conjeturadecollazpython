"""Codex B · R431–438. Todas las parejas de los representantes t=0.
Recupera los encuentros con tritos, los contrasta con los valores de T
y vuelve a contar por grupos independientes a cada fecha anterior al 2.
"""
from collections import Counter, defaultdict
from itertools import pairwise
from math import comb
from pathlib import Path
from typing import NamedTuple
import argparse
import csv
import runpy
import sys

F = runpy.run_path(str(Path(__file__).with_name("CodexBFraccionDelMapa.py")))
W, T, tinta = (F[k] for k in ("W", "T", "tinta"))
assert __debug__ and len(W) == 6800


class Rama(NamedTuple):
    x: int
    d: int
    tritos: bytes
    ruta: tuple[int, ...]


def calcula(x):
    r = [x]
    while r[-1] > 2:
        r.append(T(r[-1]))
        assert len(r) < 2000
    assert r[-1] == 2 and 2 not in r[:-1]
    return tuple(r)


def rama(r, H):
    x, d = r[0], len(r)-1
    f = tinta(x, d)
    c = 8**(H-d)*f
    p = 8**(H-d)*(8**(d+1)-55*f)
    assert p == 8**(H+1)-55*c
    t = bytearray()
    for _ in range(d):
        c, s = divmod(c, 3)
        t.append(s)
    return Rama(x, d, bytes(t), r)


def largo(a, b):
    for u, (v, w) in enumerate(zip(a.tritos, b.tritos)):
        if v != w:
            return u
    return min(a.d, b.d)


def orden():
    rutas = [calcula(x) for x in sorted(W)]
    H = max(map(len, rutas))-1
    ramas = sorted((rama(r,H) for r in rutas), key=lambda t: t.tritos)
    assert len({a.tritos for a in ramas}) == len(ramas)
    return ramas, [largo(a,b) for a,b in pairwise(ramas)]


def control_directo(ramas, enlaces):
    # Para cada par se valida la igualdad y, cuando existe, el paso
    # anterior. Las fechas al primer 2 son mínimas por construcción.
    puntos, capas = Counter(), Counter()
    vecinos = {}
    incluidos, maximo = 0, None
    rutas = [tuple(reversed(a.ruta)) for a in ramas]
    for i, a in enumerate(ramas[:-1]):
        u = a.d
        p = rutas[i]
        for j in range(i+1, len(ramas)):
            if enlaces[j-1] < u:
                u = enlaces[j-1]
            q = rutas[j]
            assert p[u] == q[u]
            if u+1 < len(p) and u+1 < len(q):
                assert p[u+1] != q[u+1]
            else:
                incluidos += 1
            if j == i+1:
                vecinos[p[u]] = u
            puntos[p[u]] += 1
            capas[u] += 1
            if maximo is None or maximo[0] < u:
                maximo = u, a.x, ramas[j].x, p[u]
    assert set(puntos) == vecinos.keys()
    return puntos, capas, incluidos, maximo


def por_capas(ramas, puntos, capas):
    # Conteo independiente a partir de la órbita, sin claves ni orden.
    H = max(a.d for a in ramas)
    arriba = 0
    grupos = 0
    dobles = 0
    mezcla = 0
    for u in reversed(range(H+1)):
        c = Counter()
        hijos = defaultdict(set)
        for a in ramas:
            if u <= a.d:
                z = a.ruta[a.d-u]
                c[z] += 1
                if u < a.d:
                    hijos[z].add(a.ruta[a.d-u-1])
        assert all(len(t) <= 2 for t in hijos.values())
        grupos += len(c)
        dobles += sum(len(t) == 2 for t in hijos.values())
        mezcla += sum(len(t) == 2 and z in W for z,t in hijos.items())
        cuenta = sum(comb(n, 2) for n in c.values())
        assert capas[u] == cuenta-arriba
        arriba = cuenta
    assert arriba == puntos.total() == comb(len(ramas), 2)
    assert len(puntos) == len(ramas)-1-mezcla
    return grupos, dobles, mezcla


def tabla(ramas, enlaces):
    c = csv.writer(sys.stdout, lineterminator="\n")
    c.writerow(["fila", "x", "d_x", "y", "d_y", "u", "fecha_x", "fecha_y", "vertice"])
    for j, ((a,b), u) in enumerate(zip(pairwise(ramas), enlaces)):
        assert a.ruta[a.d-u] == b.ruta[b.d-u]
        c.writerow([j,a.x,a.d,b.x,b.d,u,a.d-u,b.d-u,a.ruta[a.d-u]])


def resumen(ramas, enlaces):
    puntos, capas, incluidos, mayor = control_directo(ramas,enlaces)
    grupos, dobles, mezcla = por_capas(ramas,puntos,capas)
    print("t0", len(ramas), "pares", puntos.total(), "vecinos", len(enlaces))
    print("vertices_distintos_de_primera_V", len(puntos), "visitas_distintas", grupos)
    print("bifurcaciones", dobles, "bifurcaciones_que_son_semilla", mezcla)
    print("pares_con_un_origen_como_vertice", incluidos)
    print("u_min", min(capas), "u_max", max(capas), "ejemplo_u_max_x_y_vertice", *mayor[1:])
    print("vertices_frecuentes", *puntos.most_common(12))
    print("capas_frecuentes", *capas.most_common(12))
    print("OK")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tabla", action="store_true")
    (tabla if p.parse_args().tabla else resumen)(*orden())
