"""Sigue la misma componente al variar altura, plazo y visitas admitidas."""
import argparse
import json
from collections import Counter, defaultdict
from pathlib import Path

from control_derechas import elegido, votar
from control_fibra_total import codigo, contactos, ficha, indice
from control_regreso_total import exigir, paso, prefijo


def visitas(v, L, H):
    l = indice(v)
    j, t = ficha(l)[:2]
    if codigo(j) >= 2*L:
        yield j, t, True
    z = 9*l+2
    for i in range(1, H+1):
        z = paso(z)
        if i > t and z % 9 == 2 and 2*L <= codigo(z//9) < 4*L:
            yield z//9, i, False


def familia():
    for q in (0, 1, 2, 3, 17, 2**80+1):
        k = 8261+2**36*q
        m = 23525+3**6*2**28*q
        a = 81*k+20
        for i in range(1, 37):
            a = paso(a)
            if i == 8:
                exigir(a == 81*m+20, q)
            if i == 23:
                exigir(a == 3433859+28563737812992*q, q)
        b = (2*a-1)//3
        exigir(3*b+1 == 2*a and b == 22635+54*3**20*q <= 3*k, q)
        exigir(elegido(2*k+1) and 2*k < m < 3*k, q)
        exigir(prefijo(k*9+2, 23) == prefijo(k*9+2, 15) | prefijo(m*9+2, 15), q)
    for v, s, i in ((16523, 1270363, 7), (47051, 1270363, 0),
                    (47051, 19099, 15), (6366, 19099, 0)):
        exigir(any(t == i for _, t, _ in contactos(indice(v), 15, s)), (v, s, i))
    exigir(elegido(6366), 6366)
    print("Seis parámetros de la familia y camino 16523, 47051, 6366 verificados.")


def medir(datos, h, ejemplos):
    H, L = 6*h//5, 2 << h
    with (datos/f"{h}.hojas").open() as f:
        antes = dict(tuple(map(int, linea.split())) for linea in f)
    grupos = defaultdict(list)
    minimos = {}
    with (datos/f"{h}.lados").open() as f:
        for linea in f:
            v, w, *resto = map(int, linea.split())
            exigir(L <= w < 2*L and len(resto) == 7, linea)
            exigir(minimos.setdefault(w, resto) == resto, linea)
            grupos[w].append(v)
    historico = Path(__file__).with_name("cruce_fibra_total_20261216.jsonl")
    ref = next(r for r in map(json.loads, historico.read_text().splitlines())
               if r["serie"] == "fibra_salida" and r["indice"] == h and r["plazo"] == H)
    exigir(ref["total"] == len(grupos), h)
    votos = defaultdict(Counter)
    testigos = {}
    for w, lados in sorted(grupos.items()):
        exigir(min(v for v in lados if elegido(v)) == w, w)
        e, libres, altura, reloj, ambos, vistas, repetidas = minimos[w]
        unicas = set()
        propia = completa = False
        for v in lados:
            l = indice(v)
            base = prefijo(l, H)
            exigir({antes[s] for s in base} == {w}, (h, v))
            for j, d, primera in visitas(v, L, H):
                if primera:
                    unicas.add(j)
                if codigo(j) >= 4*L:
                    continue
                nuevas = prefijo(j, H)
                exigir(base & nuevas and base | nuevas == prefijo(l, d+H), (h, v, d))
                if any(antes.get(s, 2*L) < w for s in nuevas):
                    completa = True
                    propia |= primera
        exigir((not propia or e < w) and (not completa or vistas < w), w)
        votar(votos, "cambio_unica", len(unicas) == 1, altura < w)
        votar(votos, "cambio_reloj", reloj < w, altura < w)
        votar(votos, "cambio_ambos", reloj < w or altura < w, ambos < w)
        votar(votos, "cambio_primera", propia, e < w)
        votar(votos, "cambio_visita", completa, vistas < w)
        votar(votos, "cambio_repite", vistas < w, repetidas < w)
        votar(votos, "cambio_libre", libres < w, altura < w)
        votar(votos, "cambio_restante", libres < w or repetidas < w, altura < w)
        if e == w and completa:
            testigos.setdefault("visita", w)
        if libres == repetidas == w and altura < w:
            testigos.setdefault("restante", w)
        if altura == reloj == w and ambos < w:
            testigos.setdefault("combinado", w)
    exigir(ref["formula"] == votos["cambio_unica"]["formula"], h)
    for clase, w in testigos.items():
        ejemplos.append(f"h={h} H={H} {clase} w={w} lados={grupos[w]} mínimos={minimos[w]}")
    print(h, H, len(grupos), sum(map(len, grupos.values())), flush=True)
    for serie, cuenta in sorted(votos.items()):
        yield dict(serie=serie, fecha="2026-12-17", indice=h, plazo=H, **cuenta)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("datos", type=Path)
    p.add_argument("salida", type=Path)
    p.add_argument("--desde", type=int, required=True)
    p.add_argument("--hasta", type=int, required=True)
    op = p.parse_args()
    exigir(13 <= op.desde <= op.hasta <= 20, op)
    familia()
    ejemplos = []
    lineas = []
    totales = defaultdict(Counter)
    for h in range(op.desde, op.hasta+1):
        for fila in medir(op.datos, h, ejemplos):
            lineas.append(json.dumps(fila, separators=(",", ":")))
            totales[fila["serie"]].update({k: fila[k] for k in ("total", "formula", "copa", "ambas")})
    for nombre, cuentas in sorted(totales.items()):
        print(nombre, dict(cuentas))
    for tipo, contenido, sufijo in (("cruce", lineas, "jsonl"), ("ejemplos", ejemplos, "txt")):
        archivo = op.salida/f"{tipo}_cambio_altura_20261217.{sufijo}"
        archivo.write_text("\n".join(contenido)+"\n", encoding="utf-8")


if __name__ == "__main__":
    main()
