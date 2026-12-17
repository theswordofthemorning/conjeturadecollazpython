"""Verificar los extremos por la palabra de bajadas y medir las dos diferencias."""
import argparse
import json
from collections import Counter
from itertools import zip_longest
from pathlib import Path

from control_persistencia import agregar, fin, paso, valor
from control_regreso_total import exigir, factor
from control_transicion import enteros, pares


def extremo(a, ultimo):
    # Se prioriza R al principio y se reserva para el final en el otro extremo.
    r = 0
    while a != 1:
        if not ultimo and a % 3 == 2:
            a, r = (2*a-1)//3, r-1
        elif a % 2 == 0:
            a, r = a//2, r+1
        elif a % 4 == 1:
            a, r = (3*a+1)//4, r+2
        elif fin(a) % 4 == 1:
            a, r = a//2, r+1
        elif a % 3 == 2:
            a, r = (2*a-1)//3, r-1
        else:
            return a, r+factor(a+1, 2)[0]+2
    return 1, None


def fuente(z):
    a = 16*(z//27)+11
    while a % 3 == 2:
        a = (2*a-1)//3
    return a


def comprobar(v, s, K, inicial, propia, completa, fisicas, H):
    a = valor(v)
    desde, i = extremo(a, False)
    fin_inicial, j = extremo(a, True)
    visitas = []
    for k in range(K+1):
        if k == H:
            final, l = extremo(a, True)
        if k >= 2 and a % 27 == 20:
            visitas.append((k, fuente(a)))
        a = paso(a)
    exigir(0 < inicial <= propia <= completa == len(visitas), (v, s))
    exigir(sum(k <= H+2 for k, _ in visitas) == fisicas <= propia, (v, s))
    exigir(visitas[0] == (i, desde) and visitas[inicial-1] == (j, fin_inicial), v)
    exigir(visitas[propia-1] == (H+l, final) and visitas[-1] == (K, s), (v, s))
    return K-H-l, l-2


def medir(d, b, g, h, registros, estratos):
    H, L = 6*h//5, 2 << h
    datos = {s: (w, total) for s, w, m, total, *_ in enteros(b/f"base{h}")}
    plazo = {s: w for s, w, *_ in enteros(b/f"plazo{h}")}
    destino = pares(b/f"p{h}.raices")
    cuenta = Counter()
    propios, todos, masa = [], [], []
    for fila, grupo in zip_longest(enteros(d/f"extremos{h}"), enteros(g/f"grupos{h}")):
        exigir(fila and grupo and fila[:2] == grupo[:2] and fila[-2:] == (1, 1), (fila, grupo))
        v, s, K, inicial, propia, completa, fisicas = fila[:-2]
        extra, adelanto = comprobar(v, s, K, inicial, propia, completa, fisicas, H)
        exigir((extra > 0) == (propia < completa) and (adelanto > 0) == (fisicas < propia), v)
        todos.append((propia-fisicas >= 2, extra > 0))
        cuenta.update(lados=1, inicial=inicial, propia=propia, completa=completa, fisicas=fisicas,
                      anticipan=int(adelanto > 0), amplian=int(extra > 0))
        exigir(adelanto >= 2, (h, v, adelanto))
        cuenta["dos"] += int(propia-fisicas >= 2)
        cuenta["justo"] += int(adelanto == 2)
        cuenta["extra_max"] = max(cuenta["extra_max"], extra)
        cuenta["adelanto_max"] = max(cuenta["adelanto_max"], adelanto)
        w, total = datos[s]
        if v != w or not L <= w < 2*L:
            continue
        u = plazo[destino[s]]
        exigir(0 <= u <= w and (total > 1 or extra == 0), v)
        masa.append((total > 1, extra > 0))
        propios.append((propia-fisicas >= 2, extra > 0))
        cuenta.update(minimos=1, varios=int(total > 1), gana=int(extra > 0),
                      adelanta=int(adelanto > 0), baja=int(u < w), inferior=int(u < L))
        caso = int(total > 1)+int(extra > 0), int(propia-fisicas >= 2)
        estratos[caso].update(total=1, baja=int(u < w), inferior=int(u < L), base=int(u == 0))
    agregar(registros, "extremos_lados", h, H, todos)
    agregar(registros, "extremos_minimos", h, H, propios)
    agregar(registros, "extremos_masa", h, H, masa)
    return cuenta


def main():
    analizador = argparse.ArgumentParser()
    for nombre in ("datos", "base", "grupos", "cruce"):
        analizador.add_argument(nombre, type=Path)
    analizador.add_argument("inicio", type=int)
    analizador.add_argument("fin", type=int)
    args = analizador.parse_args()
    registros, filas = [], []
    estratos = {(i, a): Counter() for i in range(3) for a in range(2)}
    claves = ("lados inicial fisicas propia completa anticipan amplian adelanto_max extra_max "
              "minimos varios adelanta gana baja inferior dos justo").split()
    print("h", *claves)
    for h in range(args.inicio, args.fin+1):
        f = medir(args.datos, args.base, args.grupos, h, registros, estratos)
        print(h, *(f[k] for k in claves), flush=True)
        filas.append(f)
    print("total", *((max if k.endswith("_max") else sum)(f[k] for f in filas) for k in claves))
    print("tipo dos_o_mas total baja inferior base")
    for caso, c in estratos.items():
        print(*caso, *(c[k] for k in ("total", "baja", "inferior", "base")))
    with args.cruce.open("w", encoding="ascii") as f:
        for r in registros:
            print(json.dumps(r, separators=(",", ":")), file=f)


if __name__ == "__main__":
    main()
