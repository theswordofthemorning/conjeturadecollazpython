"""Comprobaciones independientes y resumen del mapa de plazos de Avocetas."""

import argparse
import csv
import subprocess
from collections import Counter, defaultdict
from pathlib import Path


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def lee(ruta):
    with ruta.open(encoding="ascii") as f:
        for r in csv.DictReader(f):
            yield {k: (tuple(tuple(map(int, t.split("/"))) for t in v.split())
                       if k == "pares" else int(v)) for k, v in r.items()}


def comprueba(ejecutable, L, plazo):
    # Para todos los menores se siguen los caminos completos hasta
    # repetición. Se conservan incluso las revisitas por otros orígenes.
    fechas = {}
    filas = []
    grupos = {}
    for n in range(1, L+1):
        camino = {}
        y = n
        while y not in camino:
            exige(len(camino) < plazo, n)
            camino[y] = len(camino)
            y = y + (y+1)//2 if y%2 else y//2
        if n > 1:
            cruces = [(d, fechas[y]) for y, d in camino.items() if y in fechas]
            pares = tuple((d, k) for d, k in cruces if not any(
                a <= d and b <= k and (a < d or b < k) for a, b in cruces))
            cuadrado = min(max(d, k) for d, k in cruces)
            igual = min(d for d, k in cruces if k <= d)
            texto = " ".join(f"{d}/{k}" for d, k in pares)
            filas.append(f"{n},{igual},{cuadrado},{texto}")
            if texto not in grupos:
                grupos[texto] = [n, 0, 0, 0, 0, 0, 0, 0]
            t = grupos[texto]
            t[1] = n
            t[2] += 1
            t[3] += n
            t[4] ^= n
            t[5] += int(igual > cuadrado)
            if igual-cuadrado > t[6]:
                t[6], t[7] = igual-cuadrado, n
        for y, d in camino.items():
            fechas[y] = min(fechas.get(y, d), d)
    agregados = [",".join(map(str, t+[texto])) for texto, t in grupos.items()]
    for factor in (0, 2, 8):
        for modo, esperado in (("directo", filas), ("resumen", agregados)):
            r = subprocess.run([str(ejecutable.resolve()), str(L), str(plazo), str(factor), modo],
                               check=True, capture_output=True, text=True)
            datos = r.stdout.splitlines()[1:]
            exige(len(datos) == len(esperado), factor, modo)
            for a, b in zip(datos, esperado):
                exige(a == b, a, b, factor, modo)
    print(f"Coinciden {L-1} orígenes y {len(agregados)} diagramas en tres particiones")


def resumen(ruta, L, cierres, salida):
    anchos = defaultdict(list)
    totales = Counter()
    enlaces = Counter()
    cuadrados = Counter()
    descensos = Counter()
    maximo = 0
    antes = 1
    usados = set()
    for r in lee(ruta):
        a = r["primero"]
        b = r["ultimo"]
        c = r["cantidad"]
        u = r["pares"]
        exige(antes < a <= b <= L and 1 <= c <= b-a+1 and len(u) and u[-1][1] == 0,
              "datos", r)
        antes = a
        exige(u not in usados, "diagrama repetido", r)
        usados.add(u)
        exige(all(d < e and k > h for (d, k), (e, h) in zip(u, u[1:])), r)
        exige(0 <= r["anticipados"] <= c and (r["ventaja"] > 0) == bool(r["anticipados"]), r)
        exige((a <= r["testigo"] <= b) if r["ventaja"] else r["testigo"] == 0, r)
        anchos[len(u)].append(r)
        for k in ("cantidad", "anticipados", "suma"):
            totales[k] += r[k]
        totales["xor"] ^= r["xor"]
        enlaces[u[0][0]] += c
        cuadrados[min(max(j, k) for j, k in u)] += c
        descensos[u[-1][0]] += c
        maximo = max(maximo, u[-1][0], u[0][1])
    exige(totales["cantidad"] == L-1 and totales["suma"] == L*(L+1)//2-1, "total")
    exige(totales["xor"] == (1 ^ (L, 1, L+1, 0)[L%4]), "xor")
    if cierres:
        v = L-1
        for fila in lee(cierres):
            d = fila["d"]
            v -= enlaces[d]
            exige(fila["esperan"] == v, "enlaces", d, v)
        exige(v == 0, "sin cerrar")
    if salida:
        with salida.open("w", encoding="ascii", newline="") as f:
            w = csv.writer(f, lineterminator="\n")
            w.writerow(("extremo", "ancho", "origenes", "diagramas", "unicos", "anticipados",
                        "ventaja", "testigo", "primero", "ejemplo"))
            for ancho, grupo in sorted(anchos.items()):
                t = max(grupo, key=lambda r:r["ventaja"])
                r = grupo[0]
                w.writerow((L, ancho, sum(q["cantidad"] for q in grupo), len(grupo),
                            sum(q["cantidad"] == 1 for q in grupo),
                            sum(q["anticipados"] for q in grupo), t["ventaja"], t["testigo"],
                            r["primero"], " ".join(f"{d}/{k}" for d, k in r["pares"])))
    print(L, "máximos enlace cuadrado descenso rival", max(enlaces), max(cuadrados),
          max(descensos), maximo, "anticipados", totales["anticipados"], "diagramas", len(usados))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--ejecutable", type=Path)
    p.add_argument("--plazo", type=int)
    p.add_argument("--directo", type=int)
    p.add_argument("--datos", type=Path)
    p.add_argument("--limite", type=int)
    p.add_argument("--cierres", type=Path)
    p.add_argument("--salida", type=Path)
    a = p.parse_args()
    exige(a.directo or a.datos, "falta modo")
    if a.directo:
        exige(a.ejecutable and a.plazo and 2 <= a.directo <= 10000, "faltan controles")
        comprueba(a.ejecutable, a.directo, a.plazo)
    if a.datos:
        exige(a.limite and a.limite >= 2, "falta límite")
        resumen(a.datos, a.limite, a.cierres, a.salida)


if __name__ == "__main__":
    main()
