"""Demora hasta la primera salida según las visitas hasta K, por lado y componente."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_extremos import fuente
from control_persistencia import agregar, paso, valor
from control_regreso_total import exigir
from control_sincronia import reducir
from control_transicion import enteros, pares


def calendario(v, s, H, K, B):
    a = valor(v)
    camino = [a]
    for _ in range(K):
        a = paso(a)
        camino.append(a)
    exigir(a % 27 == 20 and fuente(a) == s and camino.index(a) == K, (v, s, K))
    n = a//27
    fechas = [i for i in range(H+3, K+1) if camino[i] % 27 == 20]
    exigir(len(fechas) == B and fechas[-1] == K, (v, B))
    exigir(all(j-i >= 3 for i, j in zip(fechas, fechas[1:])), v)
    for m in range(H, K):
        r = reducir(camino[m])
        if r and r[0] == n:
            break
    else:
        raise ArithmeticError((v, n, H, K))
    _, d, u = r
    I = m+1
    exigir(I+3*d+u+3 == K, (v, I, K))
    intermedias = [i for i in range(m+2, K) if camino[i] % 27 == 20]
    patron = camino[m] % 48 == 35 and d > 0
    exigir(intermedias == ([m+4] if patron else []), (v, m, K, intermedias))
    if patron:
        exigir(camino[I] % 27 != 20, v)
    if B >= 3:
        exigir(I-H >= 3*B-5 and fechas[-3] <= m, (v, fechas, I))
        if I-H <= 3*B-4:
            exigir(fechas[-2] == m+4 and fechas[-3] >= m-1 and patron, (v, m))
    return I-H, intermedias, fechas


def analizar(base, extremos, hojas, h, tabla, conteos, testigos):
    H, L = 6*h//5, 2 << h
    grupos = {s: (w, total) for s, w, _, total, *_ in enteros(base/f"base{h}")}
    otro = {s: w for s, w, *_ in enteros(base/f"plazo{h}")}
    raiz = pares(base/f"p{h}.raices")
    salen = {v: min(f[2::3]) for v, m, *f in enteros(hojas/f"hojas{h}_5")}
    estado = defaultdict(list)
    cuenta = Counter()
    cruces = defaultdict(list)
    for v, s, K, ini, propia, completa, fisicas, _, _ in enteros(extremos/f"extremos{h}"):
        B = completa-fisicas
        delta, internas, fechas = calendario(v, s, H, K, B)
        exigir(salen.pop(v, 0) == (delta if delta <= 5 else 0), (h, v))
        estado[s].append((B, delta, v))
        cuenta.update(lados=1, salen=int(delta <= 5), interna=int(bool(internas)),
                      tres=int(B >= 3), cuatro=int(B >= 4), seis=int(delta <= 6 and B >= 4))
        if B >= 3:
            clave = min(B, 10)
            c = tabla[clave]
            c.update(total=1, igual=int(delta == 3*B-5), cerca=int(delta == 3*B-4),
                     cinco=int(delta <= 5), seis=int(delta <= 6), siete=int(delta <= 7))
            c["min"] = min(c.get("min", delta), delta)
            if delta == 3*B-5:
                testigos.setdefault(B, (h, v, valor(v), K, delta, *fechas))
        cruces["lado"].append((B <= 3, delta <= 5))
    exigir(not salen, h)
    for s, filas in estado.items():
        w, total = grupos[s]
        exigir(total == len(filas), (h, s))
        if not L <= w < 2*L:
            continue
        u = otro[raiz[s]]
        b, d = next((b, d) for b, d, v in filas if v == w)
        B = min(b for b, _, _ in filas)
        D = min(d for _, d, _ in filas)
        exigir(D >= 3*B-5, (h, w))
        cuenta.update(minimos=1, bloqueado=int(b >= 4), propios=int(b >= 4 and D <= 5),
                      todos=int(B >= 4), baja=int(B >= 4 and u < w), base=int(B >= 4 and u == 0),
                      companero=int(b >= 4 and B < 4 and u < w), aislado=int(total == 1 and B >= 4))
        cruces["minimo"].append((b >= 4, u < w))
        cruces["todos"].append((B >= 4, u < w))
        cruces["exterior"].append((B >= 4, u == 0))
        if b >= 4:
            cruces["apoyo"].append((B < 4, D <= 5))
            cruces["rescate"].append((B < 4, u < w))
        if B >= 4 and u < w:
            print("exterior", h, w, u, B, D, total)
    for nombre, votos in cruces.items():
        agregar(conteos, "barrera_"+nombre, h, H, votos)
    return cuenta


def main():
    p = argparse.ArgumentParser()
    for campo in ("base", "extremos", "hojas", "cruce"):
        p.add_argument(campo, type=Path)
    p.add_argument("inicio", type=int)
    p.add_argument("fin", type=int)
    a = p.parse_args()
    conteos = []
    tabla = defaultdict(Counter)
    total = Counter()
    testigos = {}
    columnas = ("lados salen interna tres cuatro seis minimos bloqueado propios todos "
                "baja base companero aislado").split()
    print("h", *columnas)
    for h in range(a.inicio, a.fin+1):
        c = analizar(a.base, a.extremos, a.hojas, h, tabla, conteos, testigos)
        print(h, *(c[j] for j in columnas), flush=True)
        total.update(c)
    print("total", *(total[j] for j in columnas))
    print("B total min igual cerca cinco seis siete")
    for b, c in sorted(tabla.items()):
        print(b, *(c[j] for j in ("total", "min", "igual", "cerca", "cinco", "seis", "siete")))
    print("B h v x K demora visitas")
    for b, t in sorted(testigos.items()):
        print(b, *t)
    with a.cruce.open("w", encoding="ascii") as f:
        for registro in conteos:
            print(json.dumps(registro, separators=(",", ":")), file=f)


if __name__ == "__main__":
    main()
