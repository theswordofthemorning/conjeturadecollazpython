"""Segundo control de las 43 046 721 longitudes y el saldo a 50 tritos.

Se enumeran directamente las longitudes del primer paso impar. Para
bloques se usan árboles sin tabla, y para el saldo una descomposición
por diferencias de ganancias, con todas las sumas en enteros.
"""

import argparse
from collections import Counter
import csv
import gzip
import json
from pathlib import Path

import numpy as np

CINCO = [65535, 262143, 327679, 458751, 524287]
TOTAL = 2**373*3**50


def exigir(ok, nota):
    if not ok:
        raise ValueError(nota)


def tabla():
    previo = np.array([0], dtype=np.uint8)
    for p in range(1, 18):
        n = 3**(p-1)
        actual = np.full(3*n, 128, dtype=np.uint8)
        for a in range(0, n, 2**17):
            b = min(n, a+2**17)
            u = np.arange(a, b, dtype=np.int64)
            c = (2*u+1)%n
            mejor = 1+previo[c]
            for e in range(3, 40, 2):
                if e+p-1 >= int(mejor.max()):
                    break
                c = (4*c+1)%n
                np.minimum(mejor, e+previo[c], out=mejor)
            exigir(int(mejor.max()) <= 37, ("corte", p))
            actual[3*a+2:3*b:3] = mejor
        # El único primer movimiento de un resto 1 es la duplicación.
        for a in range(0, n, 2**17):
            b = min(n, a+2**17)
            v = np.arange(3*a+1, 3*b, 3, dtype=np.int64)
            actual[3*a+1:3*b:3] = actual[(2*v)%(3*n)]+1
        previo = actual
    return previo


def centros(r):
    y = r
    for _ in range(16):
        exigir(y%2, ("par", r))
        y = (3*y+1)//2
    capa = [(y, 0)]
    for k in range(1, 24):
        vivos = []
        for z, w in capa:
            if w+23-k >= 15:
                vivos.append((2*z, w))
            if z%3 == 2:
                c = (2*z-1)//3
                if w < 14:
                    vivos.append((c, w+1))
                elif c%3:
                    yield k, c
        capa = vivos


def histogramas(t):
    h = {}
    for j in range(2, 27, 3):
        r = ((2*j-1)//3)%9
        if r in (0, 1, 3, 6, 7):
            h[r] = np.bincount(t[j::27])
    for r in CINCO:
        pruebas = list(centros(r))
        hist = np.zeros(128, dtype=np.int64)
        for a in range(0, 3**14, 65536):
            v = np.arange(a, min(3**14, a+65536), dtype=np.int64)
            dist = np.full(len(v), 127, dtype=np.uint8)
            for k, c in pruebas:
                q = (c+27*(v << k))%(3**17)
                np.minimum(dist, t[q]+(k-15), out=dist)
            hist += np.bincount(dist, minlength=128)
        h[r] = hist
    return {r: {int(i): int(v) for i, v in enumerate(H) if v} for r, H in h.items()}


def bloques():
    hist = Counter()
    for c in range(729, 1458):
        capa, v = [(c, 0)], [100]*7
        for i in range(1, 17):
            nueva = []
            for z, p in capa:
                nueva.append((2*z, p))
                if z%3 == 2:
                    v[p+1] = min(v[p+1], i)
                    if p < 5:
                        nueva.append(((2*z-1)//3, p+1))
            capa = nueva
        exigir((v[6] == 100) == (c%3 == 0), ("bloque", c))
        hist[tuple(v[1:])] += 1
    return hist


def ganancias():
    # Desde la última capa hacia la primera. Para cada palabra se mira
    # la desigualdad completa a cada fecha, sin calcular un umbral.
    hist = bloques()
    salida = {}
    for j in range(36, -1, -6):
        nueva = {}
        for s in range(17, 85):
            if 2**(s-1) < 3**(16+j):
                nueva[s] = 3**(36-j)
            elif j < 36:
                a = 0
                for v, n in hist.items():
                    if any(2**(s+w-1) < 3**(16+j+i) for i, w in enumerate(v, 1)):
                        a += n*3**(30-j)
                    else:
                        a += n*salida.get(s+v[-1], 0)
                nueva[s] = a
        salida = nueva
    return {i: salida[i] for i in range(17, 38)}


def saldo(a, m, tablas, g):
    # Integración por capas. Cada salto de pérdida se multiplica por
    # el máximo número de casillas que puede quedar por encima de él.
    resultado, previo = 0, 0
    for s in range(17, 38):
        perdidas = 3**36-g[s]
        limite = max(sum(v for i, v in h.items() if i >= s) for h in tablas)
        resultado += (perdidas-previo)*min(m, limite*a)
        previo = perdidas
    return resultado


def filas(ruta):
    with ruta.open(newline="") as f:
        return list(csv.DictReader(f))


def verificar(lote, resumen, evidencia, recibo):
    hist = histogramas(tabla())
    g = ganancias()
    u = {int(s["nivel"]): s for s in filas(evidencia/"recibo16"/"balance.csv")}
    pendientes = {int(v["padre"]): int(v["recibida"]) for v in filas(evidencia/"recibo16"/"pendientes.csv")}
    padres = {int(v["padre"]) for v in filas(evidencia/"minimos373.csv")}
    binario = {int(v["padre"]): int(v["despues"])
               for v in filas(recibo/"CodexBSaldo16.csv") if int(v["nivel"]) == 0}
    resultados = {}
    perfiles = set()
    with gzip.open(lote, "rt") as f:
        for fila in f:
            caso, r, tipo, obs = json.loads(fila)
            exigir([caso, tipo] == ["P"+str(r), "padre"] and r in padres, ("padre", r))
            padres.remove(r)
            grupo = r if r in CINCO else r%9
            A = binario.get(r, int(u[0]["maximo"]))
            M = pendientes.get(r, 2**373*3**14//10**7)
            L = saldo(A, M, [hist[grupo]], g)
            resultados[r] = L
            dato = obs[0][3]
            exigir((grupo, A, M, L) == (dato["grupo"], int(dato["A"]), int(dato["M"]), int(dato["saldo"])),
                   ("saldo", r))
            exigir(dato["piso"] == (TOTAL-L)*10**14//TOTAL and
                   (L*10**7 < TOTAL) == (obs[0][2] == "supera"), ("meta", r))
            if len(obs) > 1:
                d = obs[1][3]
                exigir(d["grupo"] == grupo and d["longitud"] == {str(i): v for i, v in hist[grupo].items()}
                       and d["ganancias"] == {str(i): v for i, v in g.items()}, ("conteos", r))
                perfiles.add(grupo)
    exigir(not padres and perfiles == set(hist), "cobertura")
    A = int(u[0]["suma_B"])-sum(binario.values())
    M = int(u[14]["suma_B"])-sum(pendientes[r] for r in CINCO)
    resto = saldo(A, M, [s for r, s in hist.items() if r < 9], g)
    agregados = {str(r): resultados[r] for r in CINCO}
    agregados["media"] = resto+sum(agregados.values())
    agregados["peor"] = max(resultados.values())
    agregados["resto"] = resto
    for v in filas(resumen):
        nombre = v["grupo"]
        esperado = agregados.pop(nombre)
        den = TOTAL*{"media": 6800, "resto": 6795}.get(nombre, 1)
        exigir(int(v["denominador"]) == den and esperado == int(v["abiertas"])
               and int(v["piso_x10a12"]) == 10**14*(den-esperado)//den, ("resultado", nombre))
    exigir(not agregados, "faltan agregados")
    print("Coinciden los histogramas, el saldo de cada padre, el peor y la media")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("lote", "resumen", "evidencia", "recibo"):
        p.add_argument("--"+k, type=Path, required=True)
    verificar(**vars(p.parse_args()))
