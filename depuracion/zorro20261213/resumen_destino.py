"""Cruce por mínimo y coste. Una sola voz por mínimo en cada plazo."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

from control_transicion import enteros
from control_regreso_total import exigir


def medir(ruta):
    distancias = defaultdict(list)
    for h, w, d, v, j, mascara, *camino in enteros(ruta/"caminos.txt"):
        exigir(len(camino) == 2*j+2 and camino[-1] < w, (h, w, v, camino))
        distancias[h, w].append((d, j, mascara))
    votos = defaultdict(Counter)
    cambios = defaultdict(dict)
    with (ruta/"minimos.txt").open() as archivo:
        campos = next(archivo).split()
        for linea in archivo:
            f = dict(zip(campos, map(int, linea.split()), strict=True))
            h, w, d = f["h"], f["w"], f["d"]
            c = votos["13-18" if h < 19 else "19-21", d]
            c["N"] += 1
            disponible = [(j, m) for i, j, m in distancias[h, w] if i <= d]
            exigir(bool(disponible) == bool(f["destino"]), (h, w, d))
            exigir(bool(f["red"]) == (0 <= f["final"] < w), (h, w, d))
            for campo in ("codigo", "destino", "entra", "testigo", "visita", "red", "cadena"):
                c[campo] += f[campo]
            c["ambos"] += f["entra"]*f["destino"]
            cambios[h, w][d] = f["destino"]-f["codigo"]
            if not disponible:
                continue
            j = min(r[0] for r in disponible)
            exigir((j == 0) == bool(f["testigo"]), (h, w, j))
            mascara = 0
            for k, m in disponible:
                if k == j:
                    mascara |= m
            c[f"j{j}"] += 1
            if j and not mascara & 2:
                print("sin mínimo hacia delante", h, w, d, j, mascara)
                c["reves"] += 1
            if not f["codigo"] and not f["visita"]:
                c[f"r{j}"] += 1
    for d in (4, 5):
        votos["total", d] = votos["13-18", d]+votos["19-21", d]
    nombres = ("N codigo testigo destino entra ambos red cadena j0 j1 j2 j3 j4 reves "
               "r0 r1 r2 r3 r4").split()
    print("grupo d", *nombres)
    for (grupo, d), c in sorted(votos.items()):
        exigir(c["destino"] == sum(c[f"j{j}"] for j in range(5)), c)
        print(grupo, d, *(c[k] for k in nombres))
        if grupo == "total":
            n, f, g, i = (c[k] for k in ("N", "destino", "entra", "ambos"))
            print("entradas adicionales, hueco, I-FC", g-i, n-f-g+i, Fraction(i*n-f*g, n*n))
    for nombre, conjunto in (("13-18", range(13, 19)), ("19-21", range(19, 22))):
        print(nombre, "cambios de ganancia", sorted(Counter(
            (v[4], v[5]) for (h, _), v in cambios.items() if h in conjunto).items()))


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--salida", required=True, type=Path)
    medir(opciones.parse_args().salida)
