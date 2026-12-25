"""Extensión del recuento de 373 bits desde 14 hasta 50 tritos de t.

Una tabla para 17 pasos impares inversos y seis bloques de seis
tritos adicionales. No se necesita conocer la ubicación de las
casillas que sobrevivieron al recuento de F4-362.
"""

import argparse
from collections import Counter
import csv
from functools import cache
import gzip
import json
from pathlib import Path

import numpy as np


CINCO = (65535, 262143, 327679, 458751, 524287)
RESTOS = (0, 1, 3, 6, 7)
N = 3**14
B = 2**373
AUMENTO = 3**36
INFINITO = 96


def pedir(ok, nota):
    if not ok:
        raise ValueError(nota)


def franjas(n):
    for j in range(0, n, 2**18):
        yield slice(j, min(j+2**18, n)), np.arange(j, min(j+2**18, n), dtype=np.int64)


def tablas(hasta):
    """El mínimo al consumir p impares depende sólo de z mod 3^p.

    z=3u+2 permite invertir el impar ya o retroceder dos pares e
    intentarlo en 4u+2. Duplicación para acotar la segunda alternativa.
    Si z=3u+1 se empieza obligatoriamente con un par.
    """
    anterior = np.zeros(1, dtype=np.uint8)
    for p in range(1, hasta+1):
        n = len(anterior)
        actual = np.empty(n, dtype=np.uint8)
        for caja, u in franjas(n):
            actual[caja] = 1+anterior[(2*u+1)%n]
        a, b, duplo = 4%n, 2%n, 2
        while p+duplo < int(actual.max()):
            pedir(duplo <= 64, ("sin convergencia", p))
            nueva = np.empty_like(actual)
            for caja, u in franjas(n):
                otra = duplo+actual[(a*u+b)%n]
                nueva[caja] = np.minimum(actual[caja], otra)
            actual = nueva
            a, b = a*a%n, (a*b+b)%n
            duplo *= 2
        pedir(int(actual.max()) < INFINITO-1, ("inversión", p))
        anterior = np.full(3*n, INFINITO, dtype=np.uint8)
        anterior[2::3] = actual
        for caja, u in franjas(n):
            anterior[1::3][caja] = 1+actual[(2*u)%n]
        yield anterior


def centros(r):
    """Desde T^16(r) se invierten quince impares en a lo sumo 23 pasos."""
    z = 3**16*((r+1)//65536)-1
    pila = [(z, 0, 0)]
    while pila:
        v, i, j = pila.pop()
        if not v%3:
            continue
        if i == 15:
            yield j, v
            continue
        for a in range(3-v%3, 23-j-(14-i)+1, 2):
            pila.append((((v << a)-1)//3, i+1, j+a))


def histograma(tabla, r):
    if r in RESTOS:
        u = ((r-1)*5)%9
        tiempos = tabla[3*u+2::27]
    else:
        # u = 2^15 t mod 3^14 también recorre todas las columnas.
        tiempos = np.full(N, INFINITO, dtype=np.uint8)
        for j, c in centros(r):
            parte = tabla[c%27::27].copy()
            for caja, u in franjas(N):
                otras = (j-15)+parte[(c//27+(u << (j-15)))%N]
                np.minimum(tiempos[caja], otras, out=tiempos[caja])
    pedir(len(tiempos) == N and int(tiempos.max()) <= 37, ("anchura", r))
    return {int(s): int(n) for s, n in enumerate(np.bincount(tiempos)) if n}


def ganancias():
    """Seis bloques independientes de seis tritos. La cuenta es determinista."""
    tablas6 = list(tablas(6))
    perfiles = {}
    for b in range(0, 36, 6):
        opciones = Counter()
        for c in range(3**6):
            if c%3 == 0:
                continue
            limite = max((3**(16+b+i)).bit_length()-int(t[c%len(t)])
                         for i, t in enumerate(tablas6, 1))
            opciones[limite, int(tablas6[-1][c])] += 1
        perfiles[b] = opciones

    @cache
    def cuenta(s, b):
        if 2**(s-1) < 3**(16+b):
            return 3**(36-b)
        if b == 36 or 2**(s-1+36-b) >= 3**52:
            return 0
        return sum(n*(3**(30-b) if s <= limite else cuenta(s+k, b+6))
                   for (limite, k), n in perfiles[b].items())

    for U in range(16, 53):
        pedir(82*2**((3**U).bit_length()-1) < 81*3**U, ("orden", U))
    g = {s: cuenta(s, 0) for s in range(17, 38)}
    pedir(0 < g[37] <= g[17] == AUMENTO and all(g[s] >= g[s+1] for s in range(17, 37)),
          "orden de ganancias")
    return g


def limite(A, M, H, g):
    """Cota sin asumir posiciones. A es el saldo binario y M el mixto.

    Se llenan primero las columnas que menos ganan. H[s] acota cuántas
    columnas tienen coste al menos s, por unidad de saldo binario.
    """
    cuenta, salida = 0, 0
    for s in range(37, 16, -1):
        c = min(M, H[s]*A)
        pedir(c >= cuenta, "orden de columnas")
        salida += (c-cuenta)*(AUMENTO-g[s])
        cuenta = c
    pedir(cuenta == M and salida < M*AUMENTO, "balance de capacidad")
    return salida


def leer(carpeta, nombre):
    with (carpeta/("CodexB"+nombre+"16.csv")).open(newline="") as f:
        return list(csv.DictReader(f))


def generar(padres, recibo, salida, resumen):
    lista = sorted(int(s.split()[0]) for s in padres.read_text().splitlines())
    union = {int(r["nivel"]): r for r in leer(recibo, "Union")}
    saldos = {(int(r["padre"]), int(r["nivel"])): int(r["despues"]) for r in leer(recibo, "Saldo")}
    pendientes = {int(r["padre"]): int(r["abiertas"]) for r in leer(recibo, "Pendientes")}
    pedir(len(lista) == len(set(lista)) == 6800 and len(pendientes) == 446, "padres")
    pedir(int(union[0]["denominador"]) == B and int(union[14]["denominador"]) == N*B, "denominador")
    for t in tablas(17):
        ultima = t
    g = ganancias()
    h = {r: histograma(ultima, r) for r in RESTOS+CINCO}
    colas = {r: {s: sum(v for i, v in hist.items() if i >= s) for s in g} for r, hist in h.items()}
    envolvente = {s: max(colas[r][s] for r in RESTOS) for s in g}
    total = B*N*AUMENTO
    resultados = {}
    vistas = set()
    with salida.open("xb") as f:
        with gzip.GzipFile(filename="", fileobj=f, mode="wb", mtime=0, compresslevel=6) as z:
            for r in lista:
                clave = r if r in CINCO else r%9
                A = saldos.get((r, 0), int(union[0]["abiertas"]))
                M = pendientes.get(r, (B*N-1)//10**7)
                L = limite(A, M, colas[clave], g)
                metadatos = dict(grupo=clave, A=str(A), M=str(M), saldo=str(L), piso=10**14*(total-L)//total)
                metadatos["cota_M"] = "recibo" if r in pendientes else "umbral"
                metadatos["cota_A"] = "recibo" if r in CINCO else "peor"
                obs = [[7, "saldo50", "supera" if L*10**7 < total else "pendiente", metadatos]]
                if clave not in vistas:
                    perfil = dict(grupo=clave, longitud=h[clave], ganancias=g)
                    obs.append([14, "columnas50", "certificado", perfil])
                    vistas.add(clave)
                z.write((json.dumps(["P"+str(r), r, "padre", obs], separators=(",", ":"))+"\n").encode())
                resultados[r] = L
    pedir(len(vistas) == 10, "faltan histogramas")
    A = int(union[0]["suma"])-sum(saldos[r, 0] for r in CINCO)
    M = int(union[14]["suma"])-sum(saldos[r, 14] for r in CINCO)
    resto = limite(A, M, envolvente, g)
    suma = resto+sum(resultados[r] for r in CINCO)
    peor = max(resultados, key=resultados.get)
    superan = sum(v*10**7 < total for v in resultados.values())
    with resumen.open("x", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(("grupo", "denominador", "abiertas", "piso_x10a12"))
        for nombre, numero, s in ([(r, 1, resultados[r]) for r in CINCO]+[
                ("resto", 6795, resto), ("media", 6800, suma), ("peor", 1, resultados[peor])]):
            piso = (total*numero-s)*10**14//(total*numero)
            w.writerow((nombre, total*numero, s, piso))
            print(nombre, piso)
    print("Peor", peor, "sobre la meta con estas cotas", superan)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for k in ("padres", "recibo", "salida", "resumen"):
        p.add_argument("--"+k, type=Path, required=True)
    generar(**vars(p.parse_args()))
