"""Cinco reglas en cada uno de los 6800 padres, a plazo 16. Se parte
de una coincidencia simultánea que se puede controlar directamente.
--buscar recupera las cinco elevaciones por orden de desplazamiento.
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
exigir = F["exige"]
C = 306100348249956412545203882181381299934023593
Z = 606488274768306881332050690497038504135402985
ELEVACIONES = {0: 701, 1: 686, 3: 2754, 6: 15942, 7: 1408}
PASO = 2*3**104


def salto(n, h):
    a, p = F["pasos"](n, h)
    return a[-1], p[-1]


def testigo():
    # Tres entradas a 148. La del centro comparte a los dos pasos
    # el precio de una cuarta, situada ocho unidades más arriba.
    for d in (-10, -2, 0):
        exigir(salto(C+d, 148) == (Z, 94), ("coincidencia", d))
    c, w = salto(C, 2)
    exigir(w == 1 and c%3 == 1 and salto(c+8, 146) == (Z, 93), "cuarta entrada")


def plantilla(b):
    z, w = salto(Z+3**94*b, 20)
    if w != 12 or z%3 != 2:
        return None
    x = (2*z-1)//3
    if not 0 < x < PASO or x%9 not in ELEVACIONES:
        return None
    centro = C+(b << 148)
    anterior = (3*centro+1)//4
    primeros, ultimos = [], []
    for j in (1, 2):
        m = anterior+(j << 166)
        y = (2*next(v for v in (m, m+8) if v%3 == 2)-1)//3
        exigir(salto(y, 167) == (z+j*3**105, 106) and 0 < y < x+PASO*j, ("simple", b, j))
        primeros.append(y)
    for j in range(3):
        m = centro+(j << 168)
        y = (2*next(v for v in (m, m-2, m-10) if v%3 == 2)-1)//3
        exigir(salto(y, 169) == (z+j*3**106, 107) and 0 < y < x+3*PASO*j, ("triple", b, j))
        ultimos.append(y)
    return x, primeros, ultimos


def partida(x, r):
    exigir((r-x)%18 == 0, ("índice", r))
    a = (r-x)//18*pow(3**102, -1, 32768)%32768
    return x+PASO*a, a


def ausencia(x, d, datos):
    z = salto(x, d)[0]
    if z < x or next(F["buscar"](x, z, d+166, datos), None) is not None:
        return None
    return z


def buscar(padres, datos, limite):
    hallados = {}
    for b in range(limite+1):
        obj = plantilla(b)
        if not obj:
            continue
        x = obj[0]
        u = x%9
        if u in hallados or ausencia(x, 1, datos) is None:
            continue
        for r in padres:
            if r%9 != u:
                continue
            n, a = partida(x, r)
            especial = n+(PASO << 15)*(a%3)
            if ausencia(especial, 16, datos) is None:
                break
        else:
            hallados[u] = b
            print("Hallazgo", u, b, flush=True)
            if len(hallados) == 5:
                break
    return hallados


def socio(s, primeros, ultimos):
    if s%3:
        return primeros[s%3-1]+((s//3) << 167)
    return ultimos[s//3%3]+((s//9) << 169)


def generar(padres, pendientes, salida, buscar_hasta):
    testigo()
    lista = sorted(int(l.split()[0]) for l in padres.read_text().splitlines())
    with pendientes.open(newline="") as f:
        pen = {int(r["padre"]) for r in csv.DictReader(f)}
    exigir(len(lista) == 6800 and len(pen) == 446, "entradas")
    datos = 13, *F["lecturas"](13)
    if buscar_hasta is not None:
        exigir(buscar(lista, datos, buscar_hasta) == ELEVACIONES, "elevaciones")
    plantillas = {u: plantilla(b) for u, b in ELEVACIONES.items()}
    for u, (x, _, _) in plantillas.items():
        exigir(x%9 == u and ausencia(x, 1, datos), ("base", u))
    resumen = Counter()
    with salida.open("xb") as s:
        with gzip.GzipFile(filename="", fileobj=s, mode="wb", compresslevel=6, mtime=0) as g:
            for r in lista:
                x, v, w = plantillas[r%9]
                n, a = partida(x, r)
                e = a%3
                m = PASO << 15
                exigir(n%589824 == r and 0 < n < m, ("centro", r))
                z = ausencia(n+m*e, 16, datos)
                exigir(z is not None, ("corte", r))
                pares = []
                for j in (0, 1, 2, e+3, e+6):
                    k = 169 if j%3 == e else 167
                    y = socio(a+32768*j, v, w)
                    exigir(0 < y < n+m*j and salto(y, k)[0] == salto(n+m*j, 1)[0], ("regla", r, j))
                    pares.append([j, 9 if k == 169 else 3, k, str(y)])
                ficha = dict(resto=r%9, a=a, x=str(n), t=str((n-r)//589824))
                corte = dict(e=e, z=str(z), D=16, U=105, tope=182, pendiente=r in pen)
                reglas = dict(d=1, filas=pares)
                obs = [[1, "elevacion104", "elevada", ficha],
                       [13, "excepcion", "sin_visita", corte],
                       [14, "cinco_filas", "exacto", reglas]]
                g.write((json.dumps(["P"+str(r), r, "padre", obs], separators=(",", ":"))+"\n").encode())
                resumen[e, r in pen] += 1
    print("Cifra excepcional y coincidencia con los pendientes", resumen)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("padres", "pendientes", "salida"):
        p.add_argument("--"+k, type=Path, required=True)
    p.add_argument("--buscar-hasta", type=int, help="15942 para recuperar las cinco elevaciones")
    generar(**vars(p.parse_args()))
