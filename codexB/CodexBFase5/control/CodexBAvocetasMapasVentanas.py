"""Codex B. Ventanas sin encuentros y coalescencia en las rachas máximas."""

import argparse
import csv
import gzip
import importlib.util
import json
from pathlib import Path


def lector():
    ruta = Path(__file__).with_name("CodexBAvocetasMapas.py")
    nombre = importlib.util.spec_from_file_location("mapas", ruta)
    f = importlib.util.module_from_spec(nombre)
    nombre.loader.exec_module(f)
    return f


def curva(f, nivel, resumen):
    b, h, bits, d, n = nivel["cabecera"]
    f.exige([b, h, bits, d, n] == [int(resumen[k]) for k in
            ("base", "altura", "bits", "D", "columnas")], b, h, n)
    t = nivel["tablas"]
    hist = {int(k): v for k, v in t["hist"].items()}
    top = max(k for k, v in hist.items() if v[0])
    f.exige(top == int(resumen["maximo"]) and sum(v[0] for v in hist.values()) == n,
            b, h, top)
    limite = d**(2 if b == 2 else 4)
    q = int(resumen["tolera"])
    malos, solos = n, n
    tramos = {int(k): v for k, v in t["tramo"].items()}
    f.exige(set(tramos) == set(range(top)), b, h, "dominio de tramos")
    anterior = n
    for k in range(top + 1):
        cuenta, primera = hist.get(k, (0, 0))[:2]
        malos -= cuenta
        solos -= primera
        largo, i, pref, suf = tramos.get(k, [0, None, 0, 0])
        f.exige((malos**5 <= limite) == (q <= k), b, h, k, q, malos)
        if b == 3:
            f.exige((solos**5 <= limite) == (int(resumen["tolera_primera"]) <= k),
                    b, h, k, solos)
        f.exige(max(pref, suf) <= largo <= min(malos, anterior), b, h, k, largo)
        f.exige((not largo and not malos) or 1 <= i <= n + 1 - largo, b, h, k)
        anterior = largo
        if k == q:
            f.exige(malos == int(resumen["faltan"]), b, h, malos)
        yield dict(base=b, altura=h, plazo=k, fallos=malos, fallos_primera=solos,
                   largo=largo, inicio=i, prefijo=pref, sufijo=suf)


def fusion(f, numeros):
    """Primera fecha común con un solo valor, o vacío si no se unen antes de 2."""
    vivos = set(numeros)
    for j in range(4097):
        if len(vivos) == 1:
            return j, vivos.pop()
        if 2 in vivos:
            return None, None
        vivos = {f.atajo(x) for x in vivos}
    raise ValueError("sin llegada a dos dentro del corte")


def racha(f, fila, n):
    b, h, q = (fila[k] for k in ("base", "altura", "plazo"))
    i, largo = fila["inicio"], fila["largo"]
    if not largo:
        return
    d = b**h
    extremos = [i, i + largo]
    for j in range(max(i - 1, 1), min(n, i + largo) + 1):
        datos = f.literal(b, h, j, 4096)
        f.exige((datos[0] > q) == (i <= j < i + largo), b, h, j, q, datos)
    tiempos = [f.literal(b, h, j, 4096)[0] for j in range(*extremos)]
    for p in range(4):
        origenes = [j + p*d if b == 2 else 4*(j + p*d) - 1 for j in range(*extremos)]
        paso, destino = fusion(f, origenes)
        if paso is not None:
            for x in origenes:
                f.exige(f.camino(x, 4096)[destino] == paso, b, h, i, p, paso)
        yield dict(base=b, altura=h, plazo=q, inicio=i, largo=largo,
                   menor=min(tiempos), mayor=max(tiempos), rama=p,
                   primero=origenes[0], fecha=paso, destino=destino)


def comprueba_copias(f):
    """La firma de las quince columnas y las cuatro copias en binario 36."""
    s = 13532782218
    for t, plazo in enumerate([169, 217, 632, 194]):
        for j in range(15):
            i = s + j + t * 2**34
            f.exige(f.literal(2, 36, i, 4096)[0] == plazo, t, j, plazo)
            for p in range(4):
                x = i + p * 2**36
                peso = 0
                for _ in range(34):
                    peso += x % 2
                    x = f.atajo(x)
                f.exige(peso == 18 and x == 305175620 + 3**18 * (t + 4*p), j, t, p, x)


def ejecuta(carpeta, salida):
    f = lector()
    with gzip.open(carpeta / "distribuciones.json.gz", "rt", encoding="utf8") as datos:
        niveles = json.load(datos)
    with (carpeta / "CodexBAvocetasMapas.csv").open(encoding="utf8", newline="") as datos:
        resumenes = list(csv.DictReader(datos))
    curvas, rachas = [], []
    for n, r in zip(niveles, resumenes, strict=True):
        c = list(curva(f, n, r))
        curvas.extend(c)
        rachas.extend(racha(f, c[int(r["tolera"])], int(r["columnas"])))
    if any(n["cabecera"][:2] == [2, 36] for n in niveles):
        comprueba_copias(f)
    salida.mkdir(exist_ok=True)
    f.guarda(curvas, salida / "CodexBAvocetasCurvas.csv")
    f.guarda(rachas, salida / "CodexBAvocetasRachas.csv")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--carpeta", type=Path, required=True, help="salida del lector de mapas")
    p.add_argument("--salida", type=Path, required=True, help="carpeta para dos CSV nuevos")
    a = p.parse_args()
    ejecuta(a.carpeta, a.salida)


if __name__ == "__main__":
    main()
