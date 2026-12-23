"""Dos reglas sobre los mismos comienzos. Aritmética racional.

Sin argumentos compara los niveles (32^n, 5n) para n de 0 a 3 y los
plazos de un conjunto fijo. --detalle muestra una solución revisable.
El programa solo informa máximos fuertes con prueba de optimalidad.
"""

import argparse
from collections import defaultdict, deque
from fractions import Fraction
from itertools import chain
import csv
import sys

CERO = Fraction(0)
ESCALA = 10**12


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def tramo(x, d):
    a = [x]
    for _ in range(d):
        a.append(T(a[-1]))
    return tuple(a)


def peso(q):
    return Fraction(3, 3*q+1)


def suma(s):
    return sum(map(peso, s), CERO)


def exige(t, texto):
    if not t:
        raise ValueError(texto)


def topologico(rutas):
    """Ordena la unión de los caminos en dirección de T."""
    hijos = {}
    entradas = defaultdict(int)
    for a in rutas.values():
        entradas[a[0]] += 0
        for u, v in zip(a, a[1:]):
            if u not in hijos:
                hijos[u] = v
                entradas[v] += 1
    cola = deque(sorted(u for u in entradas if entradas[u] == 0))
    total = 0
    while cola:
        u = cola.popleft()
        total += 1
        yield u
        if u in hijos:
            v = hijos[u]
            entradas[v] -= 1
            if entradas[v] == 0:
                cola.append(v)
    exige(total == len(entradas), "Hay un ciclo en la unión. No se afirma un óptimo.")


def certificar(rutas, elegidas, pagos):
    exige(elegidas <= rutas.keys(), "Origen fuera de la lista")
    usados = set()
    cubiertos = set()
    exige(all(v > 0 for v in pagos.values()), "Pago negativo o nulo")
    for q, a in rutas.items():
        precio = sum((pagos.get(v, CERO) for v in a), CERO)
        exige(precio >= peso(q), "Pago insuficiente")
        if q in elegidas:
            exige(precio == peso(q), "Pago excesivo en la selección")
            for v in a:
                exige(v not in cubiertos, "Intersección o repetición")
                cubiertos.add(v)
            usados.update(a[:-1])
    exige(pagos.keys() <= cubiertos, "Hay pago en sitio libre")
    # Segundo control, ambas entradas de cada V del mapa clásico.
    exige(all(3*v+1 not in usados for v in usados if v % 2), "Dos entradas de una V")


def fuerte(rutas):
    finales = defaultdict(list)
    for q, a in rutas.items():
        finales[a[-1]].append(q)
    pagos = {}
    candidatas = []
    for v in topologico(rutas):
        mejor, resto = None, CERO
        for q in finales.get(v, ()):
            r = peso(q) - sum((pagos.get(x, CERO) for x in rutas[q]), CERO)
            if r > resto:
                mejor, resto = q, r
        if mejor is not None:
            pagos[v] = resto
            candidatas.append(mejor)
    elegidas, sitios = set(), set()
    for q in reversed(candidatas):
        if sitios.isdisjoint(rutas[q]):
            elegidas.add(q)
            sitios.update(rutas[q])
    certificar(rutas, elegidas, pagos)
    return elegidas, pagos


def calcular(N, d):
    rutas = {}
    minimos = {}
    for q in range(3, N, 6):
        a = tramo(q, d)
        if a[-1] <= 2:
            continue
        rutas[q] = a
        minimos.setdefault(a[-1], q)
    debiles = set(minimos.values())
    simples = {q:a for q,a in rutas.items() if len(set(a)) == d+1}
    fuertes, pagos = fuerte(simples)
    exige(all(minimos[a[-1]] <= q for q,a in rutas.items()), "Mínimo incorrecto")
    return rutas, debiles, fuertes, pagos


def piso(r):
    return (r.numerator*ESCALA)//r.denominator


def resumen(modo, N, d):
    rutas, b, f, pagos = calcular(N, d)
    u, v = suma(b), suma(f)
    exige(u >= v, "Un máximo supera al que lo incluye")
    return (modo, N, d, len(rutas), len(b), len(f), len(pagos),
            piso(u), piso(v), piso(u-v), len(b-f), len(f-b))


def detalle(escritor, N, d):
    rutas, b, f, pagos = calcular(N, d)
    restringida, dinero = fuerte({q:rutas[q] for q in sorted(b)
                                if len(set(rutas[q]))==d+1})
    escritor.writerow(["q","destino","reloj","disjuntas","restringida","peso","tramo",
                       "pagos_por_sitio","pagos_restringidos"])
    for q, a in rutas.items():
        p = " ".join(f"{v}={pagos[v]}" for v in a if v in pagos)
        r = " ".join(f"{v}={dinero[v]}" for v in a if v in dinero)
        escritor.writerow([q, a[-1], int(q in b), int(q in f), int(q in restringida),
                          peso(q), " ".join(map(str, a)), p, r])


def contraste():
    # Comprueba por enumeración directa la regla de las V a plazos cortos.
    for N in (32, 64):
        for d in range(16):
            rutas, b, f, _ = calcular(N, d)
            tope_b, tope_f = CERO, CERO
            for m in range(1 << len(rutas)):
                s = [q for i,q in enumerate(rutas) if m & (1 << i)]
                if len({rutas[q][-1] for q in s}) == len(s):
                    tope_b = max(tope_b, suma(s))
                usados = set(chain.from_iterable(rutas[q][:-1] for q in s))
                if all(3*v+1 not in usados for v in usados if v % 2):
                    tope_f = max(tope_f, suma(s))
            exige(suma(b) == tope_b and suma(f) == tope_f, "Falla el control exhaustivo")


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--detalle", nargs=2, type=int, metavar=("N","d"))
    a = p.parse_args()
    w = csv.writer(sys.stdout, lineterminator="\n")
    if a.detalle:
        N,d = a.detalle
        if min(N,d) < 0:
            p.error("Los cortes deben ser naturales")
        detalle(w, N, d)
        return
    contraste()
    w.writerow(["modo","N_excluido","d","activas","reloj","disjuntas","sitios_con_pago",
                "piso_1e12_reloj","piso_1e12_disjuntas","piso_1e12_diferencia",
                "solo_reloj","solo_disjuntas"])
    for n in range(4):
        w.writerow(resumen("nivel", 32**n, 5*n))
    for d in range(151):
        w.writerow(resumen("fijo", 1024, d))


if __name__ == "__main__":
    principal()

