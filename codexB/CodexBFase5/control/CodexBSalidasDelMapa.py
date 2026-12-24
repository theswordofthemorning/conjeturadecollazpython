"""Codex B · R458–468. Dos cuentas independientes de las primeras V.
Recorre uno a uno los pasos de los viajeros y calcula el grafo de
las aristas observadas. Contrasta con las alturas desde el primer 2.
"""
from collections import Counter, defaultdict, deque
from itertools import pairwise
from pathlib import Path
import csv
import runpy
import argparse
import sys

V = runpy.run_path(str(Path(__file__).with_name("CodexBVecinos.py")))
T, W, calcula = (V[k] for k in ("T", "W", "calcula"))
M = 589824
assert __debug__ and 327679 in W and len(W) == 6800


def muestras():
    yield "t0", sorted(W)
    yield "r327679", [327679+M*i for i in range(8192)]
    yield "r327679_c23_h7", [327679+M*(23+3**7*i) for i in range(8192)]


def referencias(semillas):
    # Para cada vértice con dos entradas se toma la primera llegada
    # por cada lado, contando la semilla como una posible entrada.
    rutas = [calcula(x) for x in semillas]
    altura = {}
    antes = {x: {None: 0} for x in semillas}
    for r in rutas:
        for u, z in enumerate(reversed(r)):
            assert altura.setdefault(z, u) == u
        for j, (v, w) in enumerate(pairwise(r), 1):
            a = antes.setdefault(w, {})
            a[v] = min(a.get(v, j), j)
    assert all(len(h) <= 2 for h in antes.values())
    citas = {z: max(h.values()) for z, h in antes.items() if len(h) == 2}
    assert len(citas) == len(semillas)-1
    assert not {1, 2}.intersection(citas)
    entrada = [len(r)-1 for r in rutas]
    return citas, entrada, altura


def observado(semillas, citas, entrada):
    # El grafo se actualiza sin conocer ciclos ni los tramos futuros.
    pasos, candidatos = set(), set()
    visitas = set(semillas)
    salidas = set(semillas)
    frontera = set(semillas)
    assert len(visitas) == len(semillas)
    por_fecha = Counter(citas.values())
    vencen = defaultdict(set)
    for z, k in citas.items():
        vencen[k].add(z)
    dos = min(entrada)+2
    for k in range(max(entrada)+3):
        nuevos = set()
        if k:
            llegar = set()
            for v in frontera:
                w = T(v)
                llegar.add(w)
                if v in pasos:
                    continue
                pasos.add(v)
                salidas.discard(v)
                if w in visitas:
                    assert w not in candidatos
                    candidatos.add(w)
                    nuevos.add(w)
                else:
                    visitas.add(w)
                    salidas.add(w)
            frontera = llegar
        assert len(salidas)+len(candidatos) == len(semillas)
        assert len(salidas) == len(visitas)-len(pasos)
        assert salidas <= frontera
        assert nuevos == vencen[k] | ({2} if k == dos else set())
        assert int(k >= dos) == int(2 in candidatos)
        estrictas = len(candidatos)-int(k >= dos)
        assert len(semillas) == estrictas+len(salidas)+int(k >= dos)
        assert por_fecha[k] == len(nuevos-{2})
        yield k, len(frontera), len(salidas), len(candidatos), estrictas, por_fecha[k]
    assert not salidas and set(citas) | {2} == candidatos
    assert pasos == visitas


def clausura(semillas):
    # Búsqueda por capas desde todos los orígenes a la vez. Para
    # cerrar el grafo basta conocer el sucesor de cada punto único.
    dist = {x: (0, x) for x in semillas}
    q = deque(semillas)
    indeg = Counter()
    while q:
        x = q.popleft()
        w = T(x)
        indeg[w] += 1
        if w not in dist:
            k, base = dist[x]
            assert k < 2000 and len(dist) < 4000000
            dist[w] = (k+1, base)
            q.append(w)
    # Al quitar las hojas una tras otra, sólo permanecen los ciclos.
    q.extend(x for x in dist if not indeg[x])
    while q:
        w = T(q.popleft())
        indeg[w] -= 1
        if not indeg[w]:
            q.append(w)
    assert {x for x in dist if indeg[x]} == {1, 2}
    k = 1+max(f for f, _ in dist.values())
    ultimos = sorted((x, base, T(x), *dist[T(x)]) for x, (d, base) in dist.items()
                     if d+1 == k)
    return k, ultimos, dist


def informe(nombre, semillas, filas):
    assert all(x % M in W and x % 3 != 2 for x in semillas)
    plazo, aristas, dist = clausura(semillas)
    citas, entrada, altura = referencias(semillas)
    assert len(dist) == len(altura)+1
    cierre = max(citas.values())
    ultimas = sorted(z for z in citas if citas[z] == cierre)
    salida = list(observado(semillas, citas, entrada))
    assert plazo == min(k for k, _, s, *_ in salida if s == 0)
    assert set(ultimas) == {t[2] for t in aristas}
    if filas:
        for f in salida:
            filas.writerow((nombre, *f))
        return
    print(nombre, "N", len(semillas), "entrada_2", min(entrada), max(entrada))
    print("primera_vuelta", min(entrada)+2, "todas_las_V", cierre,
          "ultima_salida_cerrada", min(k for k, _, s, *_ in salida if s == 0))
    print("puntos_clausura", len(dist), "plazo_minimo", plazo, "ciclos", [(1, 2)])
    print("ultimas_aristas_(origen_arista,semilla,vertice,fecha_anterior,otra_semilla)", aristas)
    print("vertices_ultimos_y_alturas", [(z, altura[z]) for z in ultimas])
    print("k puntos_en_k salidas candidatos primeras_V nuevas_V")
    for k in sorted({0, 16, 37, 45, 64, 96, 128, 160, 192, 224, 256, 300, 350,
                     min(entrada)+2, cierre-1, cierre, max(entrada)}):
        if k < len(salida):
            print(*salida[k])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tabla", action="store_true")
    tabla = csv.writer(sys.stdout, lineterminator="\n") if p.parse_args().tabla else None
    if tabla:
        tabla.writerow(("muestra", "k", "puntos_en_k", "salidas", "candidatos",
                        "primeras_V", "nuevas_V"))
    for nombre, semillas in muestras():
        informe(nombre, semillas, tabla)
    if not tabla:
        print("OK")

