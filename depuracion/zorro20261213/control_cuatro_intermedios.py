"""Seis orígenes afines. Dos comprobaciones de exhaustividad de los vecinos."""
import argparse
from collections import deque
from itertools import combinations

from control_derechas import elegido
from control_regreso_total import exigir, factor, hojas, paso
from control_revision_ruta import origen
from reloj_terminales import F

# Un par (a,b) significa a+b*t para todo t natural.
M = 2**94*3**13
AMPLIACION = 2**2*3**39
L = 16384
A, B, C, D, E, U = 27759, 31655, 26709, 32087, 28911, 6954


def resto(x, m):
    a, b = x
    exigir(a > 1 and b > 0 and b % m == 0, (x, m))
    return a % m


def vertical(x):
    r = factor(x[0]+1, 2)[0]
    resto(x, 2**(r+2))
    return F(x[0]) % 4 == 1


def siguiente(x):
    a, b = x
    if resto(x, 2):
        return (3*a+1)//2, 3*b//2
    return a//2, b//2


def hijos(x):
    a, b = x
    if resto(x, 3) == 2:
        yield (2*a-1)//3, 2*b//3
    if resto(x, 4) == 1:
        yield (3*a+1)//4, 3*b//4
    if a % 2 == 0 or vertical(x):
        yield a//2, b//2


def afines(x, H):
    pendientes = [x]
    for _ in range(H):
        pendientes.append(siguiente(pendientes[-1]))
    vistos = set(pendientes)
    terminales = {}
    while pendientes:
        actual = pendientes.pop()
        rutas = set(hijos(actual))
        if not rutas:
            a, b = actual
            exigir(terminales.setdefault(a, b) == b, (a, b))
        pendientes.extend(rutas-vistos)
        vistos.update(rutas)
    return terminales


def lados():
    visita = {0: A, 22: B, 27: C, 41: D, 57: E, 86: U}
    x = 1124219, 81*M
    codigos = {}
    for j in range(87):
        if j in visita:
            v = visita[j]
            base, m = (20, 81) if v % 2 else (2, 9)
            exigir(x[0] == origen(v) and resto(x, m) == base, (j, v, x))
            k = x[1]//m
            exigir(k % 8 == 0 and (v % 2 or k % 9 == 0), (k, v))
            codigos[v] = 2*k
        if j < 86:
            x = siguiente(x)
    orden = [U, C, A, E, B, D]
    for v, w in zip(orden, orden[1:]):
        exigir(v < w and codigos[v] < codigos[w], (v, w))
    exigir(3*codigos[D] <= 7*M and codigos[A] == 2*M, codigos)
    exigir([v for v in orden if not elegido(v)] == [C], orden)
    return codigos


def incidencias(codigos, H):
    entradas = {}
    pendientes = {}
    for v, g in codigos.items():
        x = origen(v), (81 if v % 2 else 9)*(g//2)
        fila = afines(x, 0 if v == U else H)
        entradas[v] = fila
        for t, b in fila.items():
            exigir(pendientes.setdefault(t, b) == b, (t, b))
    orden = sorted(pendientes)
    exigir(all(pendientes[a] < pendientes[b] for a, b in zip(orden, orden[1:])), orden)
    return entradas


def controlar_margen(t, b):
    r = factor(t+1, 2)[0]
    exigir(t >= 337647 and (b*AMPLIACION) % (2**(r+3)*3**54) == 0, (t, b, r))
    for c, e in ((9, 2), (81, 20)):
        exigir(6*(c*L+e+1)*b >= 7*c*M*(t+1), (t, c))
    exigir(2**19*4**32*(t-1) > 3**51*(81*L+21), t)
    exigir(6*2**19*4**32*b > 3**51*81*7*M, t)


def comprobar_corte(H, entradas, consultas):
    tabla = {t: set() for t in consultas}
    for v in range(2*L):
        x = origen(v)
        for j in range(H+1):
            for t in consultas.keys() & hojas(x):
                tabla[t].add(v)
            x = paso(x)
    for t, b in sorted(consultas.items()):
        controlar_margen(t, b)
        esperados = {v for v, fila in entradas.items() if t in fila}
        exigir(tabla[t] == esperados, (t, tabla[t], esperados))
        print("corte", H, t, *sorted(tabla[t]))


def padres(x):
    a, b = x
    if resto(x, 2):
        yield (3*a+1)//2, 3*b//2
    if resto(x, 3) == 1:
        yield (4*a-1)//3, 4*b//3
    yield 2*a, 2*b
    if not vertical(x):
        yield 2*a+1, 2*b


def cabe(x, i):
    a, b = x
    return (2**i*(a+1) <= 3**i*(81*(L-1)+21)
            or 6*2**i*b < 3**i*81*7*M)


def inversas(t, H):
    libres = {t}
    cola = [t]
    while cola:
        for x in padres(cola.pop()):
            if cabe(x, H) and x not in libres:
                libres.add(x)
                cola.append(x)
    # Un origen y todas sus imágenes por T son coprimos con 3.
    estados = {x for x in libres if resto(x, 3)}
    carga = len(estados)
    for i in range(H-1, -1, -1):
        nuevos = {x for x in libres if resto(x, 3) and cabe(x, i)}
        for x in estados:
            a, b = x
            candidatos = [(2*a, 2*b)]
            if resto(x, 3) == 2:
                candidatos.append(((2*a-1)//3, 2*b//3))
            for y in candidatos:
                if resto(y, 3) and cabe(y, i):
                    nuevos.add(y)
        estados = nuevos
        carga += len(estados)
    visitantes = set()
    for x in estados:
        a, b = x
        for m, e, r in ((9, 2, 0), (81, 20, 1)):
            if resto(x, m) == e:
                k, g = (a-e)//m, b//m
                if k < L or 6*g < 7*M:
                    visitantes.add((2*k+r, 2*g))
    print("inversas", H, t[0], len(libres), carga)
    return visitantes


def comprobar_distancia(entradas, camino):
    grafo = {v: set() for v in entradas}
    for v, u in combinations(entradas, 2):
        if entradas[v].keys() & entradas[u].keys():
            grafo[v].add(u)
            grafo[u].add(v)
    for v, u in zip(camino, camino[1:]):
        exigir(v in grafo[u], (v, u))
    cola = deque([A])
    distancias = {A: 0}
    while cola:
        v = cola.popleft()
        for u in grafo[v]:
            if u not in distancias:
                distancias[u] = distancias[v]+1
                cola.append(u)
    exigir(distancias[U] == len(camino)-1, distancias)
    exigir(max(distancias[v] for v in (A, B, C, D)) < distancias[E], distancias)
    print("enlaces", distancias[U], *camino)


def franjas():
    # Si el intervalo tiene longitud ≥ 1, contiene al menos un entero.
    n = 7*2**41-6*3**26
    c = 6*L*3**26-7*16044*2**41
    exigir(n > 0 and c > 0 and n*2**122+c >= 7*3**26*M, (n, c))
    for h in range(13, 126):
        l = 2**(h+1)
        inferior = (6*(l-L)+7*M-1)//(7*M)
        superior = (l-16044)*2**41//(3**26*M)
        if h == 13 or h >= 120:
            print("franja", h, inferior, superior, max(0, superior-inferior+1))
        if 13 < h < 121:
            exigir(inferior > superior, h)
        elif h >= 121:
            exigir(0 < inferior <= superior and l <= 2*(13879+M*inferior)+1, h)
            exigir(16043+3**26*M*superior//2**41 < l, h)


def comprobar(metodo):
    franjas()
    codigos = lados()
    x = origen(A)
    for j in range(144):
        exigir(x > 1, j)
        x = paso(x)
    exigir(x == 1, x)
    reducida = incidencias(codigos, 15)
    completa = incidencias(codigos, 19)
    exigir(afines((1124219, 81*M), 18) == reducida[A], A)
    exigir(completa[A].keys()-reducida[A].keys() == {427335}, A)
    for H, entradas in ((15, reducida), (19, completa)):
        consultas = {}
        for v in (A, B, C, D):
            consultas.update(entradas[v])
        print("plazo", H, "terminales a controlar", len(consultas))
        if metodo in ("corte", "ambos"):
            comprobar_corte(H, entradas, consultas)
        if metodo in ("inversas", "ambos"):
            for t, b in sorted(consultas.items()):
                calculados = inversas((t, b), H)
                esperados = {(v, codigos[v]) for v, fila in entradas.items() if t in fila}
                exigir(calculados == esperados, (t, calculados, esperados))
    reducida[A] = completa[A]
    comprobar_distancia(reducida, [A, B, C, D, E, U])
    comprobar_distancia(completa, [A, B, D, E, U])


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--metodo", choices=["corte", "inversas", "ambos"], required=True)
    comprobar(opciones.parse_args().metodo)
