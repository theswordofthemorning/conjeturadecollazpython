"""Avocetas. Acuerdo de los dos relojes en el cuadrado inicial, R1593–1607.

Primer método por fecha y por puntuación de los socios. El segundo
hace el traslado de todos los rivales con prefijos firmes y arma la
lista real añadiendo un origen cada vez. Se usa el atajo con división.
"""

import argparse
from collections import Counter
from pathlib import Path
import csv


def exige(h, *datos):
    if not h:
        raise ValueError(datos)


def paso(n):
    return n//2 if n%2 == 0 else (3*n+1)//2


def borde(h):
    # Se mira cada potencia de dos. No usa las parejas de Stern–Brocot.
    q = t = y = 1
    for j in range(1, h+1):
        x = 1 << j
        if y*3 < x:
            y *= 3
        exige(y < x < 3*y)
        q = max(q, (x-1)//(x-y))
        t = max(t, (3*y-1)//(3*y-x))
    return q, t, max(q, t)*h//3


def prefijos(h, m):
    # Para cada origen, en la primera fecha con y<n ya hay respuesta
    # afirmativa en ambos modelos con k=0. Los cortes siguientes quedan
    # resueltos para todo plazo del socio. R1601 acota el último rival.
    u = 0
    total = 0
    for n in range(2, m+1):
        y = n
        p = 1
        for d in range(h+1):
            total += 1
            u = max(u, (y << d)//p)
            if y < n:
                exige(p < (1 << d))
                break
            if y%2:
                p *= 3
            y = paso(y)
    return u, total


def llegadas(h, u):
    # En cada fecha exacta, se guardan por separado el origen menor
    # y la pendiente máxima, desempatando por el origen menor.
    agenda = {}
    for x in range(1, u+1):
        y = x
        valor = 1 << h
        for k in range(h+1):
            if y not in agenda:
                agenda[y] = {}
            fila = agenda[y]
            if k not in fila:
                fila[k] = x, valor, -x
            elif (valor, -x) > fila[k][1:]:
                fila[k] = fila[k][0], valor, -x
            valor = (valor*(3 if y%2 else 1)) >> 1
            y = paso(y)
    for y in agenda:
        agenda[y] = sorted(agenda[y].items())
    return agenda


def por_fechas(h, m, u):
    agenda = llegadas(h, u)
    for n in range(2, m+1):
        real = coeficiente = h+1
        valor = 1 << h
        y = n
        pares = []
        for d in range(h+1):
            previo = real
            for k, (x, maximo, llave) in agenda.get(y, ()):
                if k >= max(real, coeficiente):
                    break
                if x < n:
                    real = min(real, k)
                if (maximo, llave) > (valor, -n):
                    coeficiente = min(coeficiente, k)
            exige(real == coeficiente, "primera discrepancia", n, d, y, real, coeficiente)
            if real < previo:
                pares.append((d, real))
            if real == 0:
                exige(y < n)
                break
            valor = (valor*(3 if y%2 else 1)) >> 1
            y = paso(y)
        yield n, tuple(pares)


def recorrido(n, h):
    w = 0
    for j in range(h+1):
        yield j, n, w
        w += n%2
        n = n + (n+1)//2 if n%2 else n//2


def por_traslado(h, m):
    # El primer cruce del origen y su descenso se cotejan explícitamente.
    # Hasta allí los prefijos previos son firmes. R1379 basta para la
    # franja y R1604 permite retirar un prefijo de pendiente menor que 1.
    tope = m+h//3
    futuros = {}
    for x in range(1, tope+1):
        for j, y, w in recorrido(x, h):
            if 3**w < 1 << j:
                break
            futuros.setdefault(y, []).append((x, j, 3**w))
    antiguos = {}
    salto = 6**h
    for n in range(1, m+1):
        if n > 1:
            nuevos = dict((j, y) for j, y, _ in recorrido(n+salto, h))
            real = alto = h+1
            pares = []
            for d, y, peso in recorrido(n, h):
                antes = alto
                real = min(real, antiguos.get(y, h+1))
                exige((y < n) == (3**peso < 1 << d), "cruce", n, d)
                for x, j, potencia in futuros.get(y, ()):
                    if j >= alto:
                        continue
                    desplazamiento, resto = divmod(nuevos[d]-y, potencia)
                    exige(resto == 0, n, d, j, x)
                    z = x+(desplazamiento << j)
                    if z < n+salto:
                        alto = j
                exige(real == alto, "traslado", n, d, real, alto)
                if alto < antes:
                    pares.append((d, alto))
                if not alto:
                    exige(y < n)
                    break
            yield n, tuple(pares)
        # La primera fecha anterior no posterior también cubre la cola.
        for j, y, _ in recorrido(n, h):
            if antiguos.get(y, h+1) <= j:
                break
            antiguos[y] = j


def directo(h, m):
    # Tercera lectura literal de los dos modelos en el margen pequeño.
    # El límite de x se obtiene por separado en cada d.
    for n in range(2, m+1):
        anterior = h+1
        pares = []
        for d, y, w in recorrido(n, h):
            real = coeficiente = anterior
            for x in range(1, (y << d)//3**w+1):
                for k, z, u in recorrido(x, anterior-1):
                    if z != y:
                        continue
                    if x < n:
                        real = min(real, k)
                    if ((3**u << d), -x) > ((3**w << k), -n):
                        coeficiente = min(coeficiente, k)
            exige(real == coeficiente, n, d, real, coeficiente)
            if real < anterior:
                pares.append((d, real))
            if real == 0:
                break
            anterior = real
        yield n, tuple(pares)


def resume(h, control):
    q, t, m = borde(h)
    exige(2 <= control <= m)
    u, fechas = prefijos(h, m)
    listas = dict(por_fechas(h, m, u))
    exige(len(listas) == m-1)
    compara = dict(por_traslado(h, m))
    exige(compara == listas, "listas distintas")
    for n, pares in directo(h, control):
        exige(listas[n] == pares, n, listas[n], pares)
    print(f"H={h} q={q} t={t} borde={m} ultimo_rival={u}")
    print(f"origenes={m-1} pares_de_origen_y_fecha_hasta_descenso_o_corte={fechas}")
    print(f"rectangulos={(m-1)*(h+1)**2} contraste_literal_hasta={control}")
    print(f"listas_distintas={len(set(listas.values()))} sin_ninguna={sum(not p for p in listas.values())}")
    print(f"con_descenso={sum(bool(p) and p[-1][1] == 0 for p in listas.values())}")
    print("anchos", *sorted(Counter(map(len, listas.values())).items()))
    return listas


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lado", type=int, required=True)
    p.add_argument("--control", type=int, required=True)
    p.add_argument("--listas", type=Path)
    a = p.parse_args()
    exige(a.lado > 0)
    listas = resume(a.lado, a.control)
    if a.listas:
        with a.listas.open("w", encoding="ascii", newline="") as salida:
            escribe = csv.writer(salida, lineterminator="\n").writerow
            escribe(("origen", "pares"))
            for n, pares in listas.items():
                escribe((n, " ".join(f"{d}/{k}" for d, k in pares)))


if __name__ == "__main__":
    principal()
