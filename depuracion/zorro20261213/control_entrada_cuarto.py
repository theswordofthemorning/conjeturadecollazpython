"""Cruce del árbol numérico con progresiones de visitantes y prefijos directos."""
import argparse
import hashlib
import json
from collections import Counter, defaultdict
from math import gcd
from pathlib import Path


def exigir(condicion, dato):
    if not condicion:
        raise ValueError(dato)


def hojas(a, b, g, c, i, limite):
    # a*k+b = g*T^(n-i)(A)+c tras i inversiones, se retrocede una fecha por arista.
    # En la raíz se desconoce el número de pasos. En una hoja se toma n=i.
    if (b-c) % gcd(a, g):
        return
    t = limite-i
    if a*2**t >= g*3**t*81 and (b+g)*2**t >= c*2**t:
        return
    for e, z in ((9, 2), (81, 20)):
        if a >= g*e and b > c+g*(z-(81 if e == 81 else 0)):
            continue
        if (g*z+c-b) % gcd(a, g*e) == 0:
            yield a, b, g, c, i, e, z
    if i < limite:
        yield from hojas(2*a, 2*b, g, 2*c, i+1, limite)
        yield from hojas(2*a, 2*b, 3*g, 2*c+g, i+1, limite)


def metas():
    # s, F mod 16, pasos finales, a, b, g con a*k+b=g*T^n(A).
    yield 0, 1, 5, 18, 2, 1
    yield 0, 1, 5, 54, 8, 1
    yield 0, 9, 5, 54, 14, 1
    for s in range(11):
        for q in (1, 3):
            for c, b, d in ((2, 2, 5), (3, 5, 4), (9, 11, 4)):
                f = (13 if c == 9 else 9)*pow(q, -1, 16) % 16
                m = c*q*3**s
                yield s, f, d, 81*m, 21*m+b*2**s, 2**s


def progresiones():
    for s, f, d, x, y, w in metas():
        paso = 2**(s+4)
        r = (2**s*(f*pow(3**s, -1, 16) % 16)-21)*pow(81, -1, paso) % paso
        for a, b, g, c, n, e, z in hojas(x, y, w, 0, 0, 24-d):
            den = g*e
            numerador = g*z+c-b-a*r
            m = gcd(paso*a, den)
            if numerador % m:
                continue
            periodo = den//m
            t = numerador//m*pow(paso*a//m, -1, periodo) % periodo
            yield s, f, d+n, r+paso*t, paso*periodo, a, b-c, g


def paso_t(a):
    return (3*a+1)//2 if a % 2 else a//2


def entradas(inicio, fin):
    por_indice = defaultdict(set)
    for s, f, j, r, m, a, b, g in progresiones():
        for k in range(inicio+(r-inicio) % m, fin, m):
            v, resto = divmod(a*k+b, g)
            if resto or v <= 0:
                continue
            if not ((v % 9 == 2 and v <= 9*k+2) or (v % 81 == 20 and v < 81*k+20)):
                continue
            y = 81*k+20
            for _ in range(s+3):
                y = paso_t(y)
            z = v
            for _ in range(j-1):
                z = paso_t(z)
            if y != z and paso_t(y) == paso_t(z):
                por_indice[k].add((s, f, j, v))
    return por_indice


def primeras(por_indice, fin):
    objetivos = set()
    prefijos = {}
    for k, visitas in por_indice.items():
        s = next(iter(visitas))[0]
        y = 81*k+20
        p = [y]
        for _ in range(s+4):
            p.append(paso_t(p[-1]))
        objetivos.update(p)
        prefijos[k] = p
    # En un mismo índice se admite x antes de consultar y.
    pendientes = objetivos.copy()
    fechas = {}
    for l in range(fin):
        for lado, a in enumerate((9*l+2, 81*l+20)):
            if lado and l in prefijos:
                fechas[l] = next(i for i, z in enumerate(prefijos[l]) if z not in pendientes)
            for _ in range(25):
                if a in pendientes:
                    pendientes.remove(a)
                a = (3*a+1)//2 if a % 2 else a//2
                if a == 1 and 1 not in pendientes and 2 not in pendientes:
                    break
    return fechas


def contar(h, valores, fechas, archivo):
    n = 2**h
    filas = sorted((k, s, f, j, a, fechas[k]) for k, visitas in valores.items()
                   if n <= k < 2*n for s, f, j, a in visitas)
    texto = "".join(" ".join(map(str, fila))+"\n" for fila in filas)
    exigir(archivo.read_text() == texto, h)
    todos = {k for k, *_ in filas}
    primeros = {k for k, s, f, j, a, i in filas if i == s+4}
    doce = {k for k in todos if k % 16 == 12}
    print(h, len(filas), len(todos), len(primeros), len(doce), len(doce & primeros))
    print("Por s y F módulo 16", sorted(Counter((s, f) for _, s, f, *_ in filas).items()))
    print("Primeras fuera de 12", len(primeros-doce))
    print(hashlib.sha256(texto.encode("ascii")).hexdigest(), archivo.name)
    return [dict(serie="entradas_cuarto", fecha="2026-12-16", indice=h, plazo=24,
                 total=n, formula=len(todos), copa=len(primeros), ambas=len(primeros)),
            dict(serie="doce_cuarto", fecha="2026-12-16", indice=h, plazo=24,
                 total=len(todos), formula=len(doce), copa=len(primeros), ambas=len(doce & primeros))]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archivos", type=Path, nargs=2, help="Filas de alturas 20 y 21, en ese orden")
    parser.add_argument("--cruce", type=Path, required=True)
    args = parser.parse_args()
    entradas_por_k = entradas(2**20, 2**22)
    print("Índices", len(entradas_por_k), flush=True)
    primera = primeras(entradas_por_k, 2**22)
    series = []
    for altura, ruta in enumerate(args.archivos, 20):
        series.extend(contar(altura, entradas_por_k, primera, ruta))
    args.cruce.write_text("".join(json.dumps(f, separators=(",", ":"))+"\n" for f in series))
