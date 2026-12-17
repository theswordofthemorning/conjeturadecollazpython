"""Orientación y distancia en las piezas antiguas. Mismos mínimos que en el censo."""
import argparse
import hashlib
import json
from contextlib import ExitStack
from collections import Counter, defaultdict
from pathlib import Path

from control_derechas import elegido, votar
from control_regreso_total import exigir


def medir(datos, referencia, ejemplos):
    h, H = referencia["h"], referencia["H"]
    L = 2 << h
    pendientes = {}
    with (datos/f"{h}.lados").open() as f:
        for linea in f:
            v, w, e, libre, altura, reloj, ambos, vistas, repetidas = map(int, linea.split())
            if v == w:
                pendientes[w] = altura, libre, repetidas
    todos, otros = Counter(), Counter()
    cruces = defaultdict(Counter)
    archivos = [p/f"{h}.{tipo}" for p in (datos, datos/"r") for tipo in ("caminos", "costes")]
    with ExitStack() as pila:
        entradas = [pila.enter_context(a.open()) for a in archivos]
        for linea, coste, linea_r, coste_r in zip(*entradas, strict=True):
            w, s, d, directo, pasos, alto, u, *ruta = map(int, linea.split())
            a, inverso, reunion, comun = map(int, coste.split())
            b, raiz, largo, ida, *_ = map(int, linea_r.split())
            c, vuelta, suma, unido = map(int, coste_r.split())
            exigir(w == a == b == c and s == raiz and largo == d, linea)
            exigir(ida == directo, linea)
            m, libre, repetidas = pendientes.pop(w)
            exigir(len(ruta) == 2*d and 0 <= pasos <= alto, linea)
            exigir(all(2*L <= a < 4*L for a in ruta[::2]), linea)
            exigir((d > 0) == (m < w) and (u == -1) == (d == 0), linea)
            exigir(directo == -1 or 0 < d <= directo <= pasos, linea)
            todos[str(d)] += 1
            if not d:
                exigir(inverso == reunion == comun == vuelta == suma == unido == -1, linea)
                continue
            exigir(suma == unido == comun == d and d <= reunion <= d+1, linea)
            exigir(inverso == -1 or inverso >= reunion, linea)
            exigir(vuelta == -1 or vuelta >= d, linea)
            exigir(m <= u < w and elegido(u), linea)
            if libre == repetidas == w:
                otros[str(d)] += 1
            votar(cruces, "sentido_coste", directo > 0, directo == d)
            votar(cruces, "sentido_raiz", alto == 0, directo == -1)
            votar(cruces, "sentido_longitud", d >= 2, directo == d)
            votar(cruces, "sentido_encuentro", inverso == d, reunion == d)
            votar(cruces, "sentido_prioridad", ida == d, vuelta == d)
            if directo != d or d >= 4:
                ejemplos.append(f"{linea.rstrip()} | {inverso} {reunion} {comun} | {vuelta} {suma} {unido}")
    exigir(not pendientes and todos == referencia["total"] and otros == referencia["restantes"], h)
    for archivo in archivos:
        print(archivo.relative_to(datos), hashlib.sha256(archivo.read_bytes()).hexdigest())
    print(h, dict(todos))
    for serie, votos in sorted(cruces.items()):
        yield dict(serie=serie, fecha="2026-12-17", indice=h, plazo=H, **votos)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    args = p.parse_args()
    muestras, lineas = [], []
    totales = defaultdict(Counter)
    referencia = Path(__file__).with_name("cadenas_altura_20261217.jsonl")
    for ref in map(json.loads, referencia.read_text().splitlines()):
        for fila in medir(args.datos, ref, muestras):
            lineas.append(json.dumps(fila, separators=(",", ":")))
            totales[fila["serie"]].update({k: fila[k] for k in ("total", "formula", "copa", "ambas")})
    for nombre, cuenta in sorted(totales.items()):
        print(nombre, dict(cuenta))
    for tipo, contenido, sufijo in (("cruce", lineas, "jsonl"), ("ejemplos", muestras, "txt")):
        archivo = args.salida/f"{tipo}_orientacion_20261217.{sufijo}"
        archivo.write_text("\n".join(contenido)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
