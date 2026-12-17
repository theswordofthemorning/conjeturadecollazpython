"""Distancia a un elegido menor en número de lados nuevos, con el plazo fijo."""
import argparse
import json
from collections import Counter, defaultdict, deque
from pathlib import Path

from control_derechas import elegido
from control_fibra_total import codigo, indice
from control_regreso_total import exigir, prefijo


def antiguos(datos, h, H, L):
    with (datos/f"{h}.hojas").open() as archivo:
        tabla = dict(tuple(map(int, linea.split())) for linea in archivo)
    # Si una componente no tiene elegido, el centinela 2L no la identifica.
    # Reconstruir esas piezas antes de calcular distancias.
    padres = {}

    def raiz(a):
        padres.setdefault(a, a)
        while padres[a] != a:
            padres[a] = padres[padres[a]]
            a = padres[a]
        return a

    observados = set()
    for v in range(2*L):
        if codigo(indice(v)) != v:
            continue
        hojas = prefijo(indice(v), H)
        s = next(iter(hojas))
        w = tabla[s]
        exigir(all(tabla[b] == w for b in hojas), (v, w))
        observados.update(hojas)
        if w == 2*L:
            exigir(not elegido(v), v)
            for b in hojas:
                padres[raiz(b)] = raiz(s)
    exigir(len(observados) == len(tabla), h)
    # Valores impares para las componentes antiguas sin elegido, pares para
    # terminales completamente nuevos. Ambos se representan con signo negativo.
    for s in padres:
        tabla[s] = -2*raiz(s)-1
    exigir(2*L not in tabla.values(), h)
    return tabla


def red(tabla, H, L):
    enlaces = {}
    desde = defaultdict(list)
    for v in range(2*L, 4*L):
        l = indice(v)
        if codigo(l) != v:
            continue
        grupo = tuple(sorted({tabla.get(s, -2*s) for s in prefijo(l, H)}))
        if len(grupo) > 1:
            enlaces[v] = grupo
            for w in grupo:
                desde[w].append(v)
    return enlaces, desde


def camino(w, enlaces, desde):
    cola = deque([w])
    previo = {w: None}
    usados = set()
    while cola:
        nodo = cola.popleft()
        for v in desde.get(nodo, ()):
            if v in usados:
                continue
            usados.add(v)
            for u in enlaces[v]:
                if u in previo:
                    continue
                previo[u] = nodo, v
                if 0 <= u < w:
                    ruta = []
                    while u != w:
                        a, b = previo[u]
                        ruta.append((a, b, u))
                        u = a
                    return ruta[::-1]
                cola.append(u)
    return []


def comprobar(enlaces, distancias, L):
    # Propagación simultánea de mínimos, sin búsqueda por origen.
    actual = {a: a if a >= 0 else 2*L for fila in enlaces.values() for a in fila}
    maximo = max(distancias.values(), default=0)
    for d in range(1, maximo+1):
        nuevo = actual.copy()
        for fila in enlaces.values():
            m = min(actual[a] for a in fila)
            for a in fila:
                if m < nuevo[a]:
                    nuevo[a] = m
        actual = nuevo
        for w, n in distancias.items():
            exigir((actual.get(w, w) < w) == (0 < n <= d), (w, n, d))


def medir(datos, h):
    H, L = 6*h//5, 2 << h
    tabla = antiguos(datos, h, H, L)
    enlaces, desde = red(tabla, H, L)
    totales = Counter()
    restantes = Counter()
    distancias = {}
    ejemplos = {}
    with (datos/f"{h}.lados").open() as archivo:
        for linea in archivo:
            v, w, _, libre, altura, _, _, _, repetidas = map(int, linea.split())
            if v != w:
                continue
            ruta = camino(w, enlaces, desde)
            d = len(ruta)
            exigir((altura < w) == bool(ruta), (v, altura, ruta))
            distancias[w] = d
            totales[d] += 1
            if libre == repetidas == w and altura < w:
                restantes[d] += 1
                ejemplos.setdefault(d, ruta)
    comprobar(enlaces, distancias, L)
    registros = Path(__file__).with_name("cruce_puentes_altura_20261217.jsonl")
    ref = {r["serie"]: r for r in map(json.loads, registros.read_text().splitlines())
           if r["indice"] == h}
    for serie, conteo in (("puente_altura", totales), ("puente_restante", restantes)):
        exigir(sum(conteo.values()) == ref[serie]["total"], (serie, h))
        exigir(conteo[1] == ref[serie]["formula" if serie == "puente_altura" else "copa"], h)
    return dict(h=h, H=H, total=dict(sorted(totales.items())),
                restantes=dict(sorted(restantes.items())), ejemplos=dict(sorted(ejemplos.items())))


def main():
    p = argparse.ArgumentParser()
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    p.add_argument("--desde", type=int, required=True)
    p.add_argument("--hasta", type=int, required=True)
    op = p.parse_args()
    exigir(13 <= op.desde <= op.hasta <= 18, op)
    with op.salida.open("w", encoding="utf-8") as f:
        for h in range(op.desde, op.hasta+1):
            fila = medir(op.datos, h)
            print(h, fila["total"], fila["restantes"], flush=True)
            print(json.dumps(fila, separators=(",", ":")), file=f, flush=True)


if __name__ == "__main__":
    main()
