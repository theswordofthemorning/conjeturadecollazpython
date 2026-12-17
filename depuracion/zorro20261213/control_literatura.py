"""Cruza el mismo lado con su componente, sus paridades y el techo tras el corte."""
import argparse
import json
from collections import Counter
from pathlib import Path

from control_derechas import elegido
from control_persistencia import valor
from control_regreso_total import exigir, paso
from control_transicion import enteros, inventario, pares


def confirmar_minimo(v, h, plazo):
    x = valor(v)
    y = x - 648
    u = v - (16 if v % 2 else 144)
    exigir(0 < u < v and elegido(u) and valor(u) == y, v)
    a = (2*x-1)//3
    exigir(0 < a < x and paso(a) == x, (v, x, a))
    peso = 0
    for j in range(plazo+1):
        exigir(x != y and 2*x >= 3*v, (v, j, x, y))
        exigir(x % 3 != 1 or x >= 3*v+1, (v, j, x))
        if j <= h:
            exigir((28 if v % 2 else 4)*3**peso >= 2**j, (v, j))
        if j in (h, h+h//8):
            exigir(81*3**peso > 2**j, (v, j))
        peso += x % 2
        x, y = paso(x), paso(y)


def bajo_techo(a, techo, memoria):
    # Basta un testigo finito hasta 1. Un exceso ya decide el filtro.
    traza = []
    while a <= techo and a not in memoria:
        exigir(len(traza) < 4096, a)
        traza.append(a)
        a = paso(a)
    resultado = a <= techo and memoria[a]
    for b in traza:
        if b <= 500000:
            memoria[b] = resultado
    return resultado


def prueba(raiz, grupos, h, archivo):
    L = 2 << h
    H = 6*h//5
    inicial, corte = inventario(raiz, f"base{h}")
    final, nuevo = inventario(raiz, f"plazo{h}")
    union = pares(raiz/f"p{h}.raices")
    exigir(set(inicial) == set(union) and union[1] == 1, h)
    minimos = {f[0] for f in inicial.values() if f[0] >= L}
    for v in minimos:
        exigir(elegido(v) and L <= v < 2*L, v)
        confirmar_minimo(v, h, H)
    laterales = {}
    totales = Counter()
    for v, s, a in enteros(grupos/f"grupos{h}"):
        if v >= L and v % 2 == 0:
            exigir(v not in laterales and s != 1, v)
            laterales[v] = (s, a)
            totales[s] += 1
    exigir(all(totales[s] == c[0] for s, c in corte.items() if s != 1), h)
    exigir(len(laterales)+corte[1][0] == L//2, h)
    exigir(sum(c[0] for c in nuevo.values()) == L//2, h)
    exigir(sum(totales[s] for s in totales if union[s] == 1)
           == nuevo[1][0]-corte[1][0], h)

    pares_h = altos = a_base = nuevos = vuelven = 0
    pendientes = sum(v % 2 == 0 for v in minimos)
    memoria = {1: True, 2: True}
    techo = (9*L+1)//16
    for k in range(L//2, L):
        x = 9*k+2
        y = x-648
        diferencia = 0
        for _ in range(h):
            diferencia += (x & 1)-(y & 1)
            x, y = paso(x), paso(y)
        pareja = x == y and diferencia == 0
        pares_h += pareja
        v = 2*k
        exigir(not pareja or v not in minimos, v)
        for _ in range(h, H+1):
            x = paso(x)
        limpio = bajo_techo(x, techo, memoria)
        altos += not limpio
        if v in laterales:
            s, a = laterales[v]
            exigir(x == a and not limpio and inicial[s][0] > 0, v)
            nace = inicial[s][0] >= L
            entra = union[s] == 1
            a_base += entra
            nuevos += nace
            vuelven += nace and entra
    fuera = len(laterales)
    exigir(nuevos == sum(c[0] for s, c in corte.items() if inicial[s][0] >= L), h)
    exigir(a_base == nuevo[1][0]-corte[1][0] and pendientes <= nuevos, h)
    print(h, H, len(minimos), pendientes, L//2, pares_h, altos, fuera,
          nuevos, a_base, vuelven, max((c[0] for s, c in corte.items() if s != 1), default=0))
    for nombre, total, formula, copa, ambas in (
            ("pares", L//2, L//2-pares_h, pendientes, pendientes),
            ("techo", L//2, altos, fuera, fuera),
            ("masa", fuera, nuevos, a_base, vuelven)):
        fila = dict(serie="literatura_"+nombre, fecha="2026-12-16", indice=h,
                    plazo=H, total=total, formula=formula, copa=copa, ambas=ambas)
        archivo.write(json.dumps(fila, separators=(",", ":"))+"\n")


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    for nombre in ("base", "grupos", "cruce"):
        p.add_argument("--"+nombre, type=Path, required=True)
    p.add_argument("--alturas", type=int, nargs="+", choices=range(13, 22), required=True)
    a = p.parse_args()
    exigir(len(set(a.alturas)) == len(a.alturas), a.alturas)
    print("h H minimos izquierdos mitad reunidos exceso fuera recientes base5 recientes5 maximo")
    with a.cruce.open("x", encoding="utf-8") as archivo:
        for h in a.alturas:
            prueba(a.base, a.grupos, h, archivo)


if __name__ == "__main__":
    principal()
