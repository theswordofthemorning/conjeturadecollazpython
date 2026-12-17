"""Puentes por un único lado de la franja nueva, contra mínimos de la red antigua."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_derechas import votar
from control_fibra_total import codigo, indice
from control_regreso_total import entradas, exigir, hojas, paso, prefijo, primero


def fechas(l, H):
    a = 9*l+2
    for i in range(1, 2*H+1):
        a = paso(a)
        if a % 9 == 2:
            yield a//9, i


def medir(datos, h, ejemplos):
    H, L = 6*h//5, 2 << h
    with (datos/f"{h}.hojas").open() as f:
        antes = dict(tuple(map(int, linea.split())) for linea in f)
    grupo = defaultdict(list)
    minimos = {}
    with (datos/f"{h}.lados").open() as f:
        for linea in f:
            v, w, _, libre, altura, _, _, _, repetidas = map(int, linea.split())
            grupo[w].append(v)
            minimos[w] = libre, altura, repetidas
    destinos = defaultdict(dict)
    for w, lados in grupo.items():
        for v in lados:
            for j, i in fechas(indice(v), H):
                if 2*L <= codigo(j) < 4*L:
                    destinos[w][j] = min(i, destinos[w].get(j, i))
    pruebas = defaultdict(dict)
    for v in range(2*L, 4*L):
        l = indice(v)
        if codigo(l) != v:
            continue
        etiquetas = prefijo(l, H)
        marcas = {antes[s] for s in etiquetas if s in antes}
        if len(marcas) < 2:
            continue
        menor = min(marcas)
        for w in marcas:
            if w <= menor or w not in grupo:
                continue
            libre, altura, repetidas = minimos[w]
            exigir(altura <= menor, (h, v, w, menor))
            j, _ = primero(l)
            if libre == w:
                exigir(all(codigo(a) >= 2*L for a, _ in entradas(j)), (h, v, w, j))
            inicial = any(antes.get(s) == w for s in hojas(9*l+2))
            i = destinos[w].get(l)
            if repetidas == w:
                exigir(i is None or i > H, (w, v, i))
            pruebas[w][v] = (menor, inicial, i)
    votos = defaultdict(Counter)
    ejemplos_h = {}
    for w, (libre, altura, repetidas) in sorted(minimos.items()):
        p = pruebas[w]
        visita = any(i is not None for _, _, i in p.values())
        inicial = any(a for _, a, _ in p.values())
        tardia = any(a and i is not None and i > H for _, a, i in p.values())
        votar(votos, "puente_altura", bool(p), altura < w)
        votar(votos, "puente_inicial", inicial, visita)
        if libre == repetidas == w and altura < w:
            votar(votos, "puente_restante", inicial, bool(p))
            votar(votos, "puente_tardio", tardia, visita)
            votar(votos, "puente_lado", any(v % 2 == 0 for v in p), any(v % 2 for v in p))
            tipo = ("cadena" if not p else "tardia" if tardia else
                    "inicial" if inicial else "cruce")
            ejemplos_h.setdefault(tipo, (w, p))
    for tipo, (w, p) in ejemplos_h.items():
        ejemplos.append(f"h={h} H={H} {tipo} w={w} lados={grupo[w]} puentes={p}")
    print(h, H, dict(votos["puente_altura"]), dict(votos["puente_restante"]), flush=True)
    for serie, cuenta in sorted(votos.items()):
        if cuenta:
            yield dict(serie=serie, fecha="2026-12-17", indice=h, plazo=H, **cuenta)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    p.add_argument("--desde", type=int, required=True)
    p.add_argument("--hasta", type=int, required=True)
    op = p.parse_args()
    exigir(13 <= op.desde <= op.hasta <= 20, op)
    ejemplos, lineas = [], []
    totales = defaultdict(Counter)
    for h in range(op.desde, op.hasta+1):
        for fila in medir(op.datos, h, ejemplos):
            lineas.append(json.dumps(fila, separators=(",", ":")))
            totales[fila["serie"]].update({k: fila[k] for k in ("total", "formula", "copa", "ambas")})
    for nombre, cuentas in sorted(totales.items()):
        print(nombre, dict(cuentas))
    for tipo, contenido, sufijo in (("cruce", lineas, "jsonl"), ("ejemplos", ejemplos, "txt")):
        archivo = op.salida/f"{tipo}_puentes_altura_20261217.{sufijo}"
        archivo.write_text("\n".join(contenido)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
