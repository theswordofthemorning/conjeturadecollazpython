"""Verifica por orígenes los saltos del mínimo de Avocetas.

El binario auxiliar sólo recorre hasta perder firmeza. No mantiene
un mapa de ganadores y no usa el resultado de un origen para podar otro.
La primera pasada lista lo que no cayó por firmeza. La segunda obtiene
rivales para esos casos. Las comparaciones se hacen con enteros de Python.
"""

import argparse
import csv
import subprocess
from pathlib import Path


def exige(hecho, *datos):
    if not hecho:
        raise ValueError(datos)


def visita(n, d):
    y = n
    w = 0
    firme = True
    for j in range(1, d + 1):
        w += y % 2
        y = (3 * y + 1 if y % 2 else y) // 2
        firme &= 3**w >= 2**j
    return y, w, firme


def saltos(archivo, limite):
    registros = []
    tramos = []
    minimo = 1
    with archivo.open(encoding="utf-8") as f:
        filas = list(csv.DictReader(f))
    exige(filas and int(filas[-1]["cantidad"]) == 0, "Se exige un último piso vacío")
    for d, fila in enumerate(filas, 1):
        exige(int(fila["d"]) == d, "fecha", d)
        n = int(fila["minimo"] or limite + 1)
        exige(minimo <= n <= limite + 1, "orden", d)
        if n > minimo:
            tramos.append((n - 1, d))
            minimo = n
        if d == len(filas):
            exige(n == limite + 1, "mínimo final")
            continue
        exige(n <= limite and int(fila["cantidad"]) > 0, "mínimo", d)
        y, w, firme = visita(n, d)
        exige(firme and y == int(fila["salida"]) and w == int(fila["peso"]),
              "trayectoria", d, n)
        if n != int(filas[d]["minimo"] or limite + 1):
            registros.append((n, d, y, w))
    return registros, tramos


def barrer(programa, limite, tramos, objetivos):
    altura = tramos[-1][1]
    tabla = [0]
    for d in range(1, altura + 1):
        j = tabla[-1]
        tabla.append(j + int(3**j < 2**d))
        exige(3**(tabla[-1] - 1) < 2**d <= 3**tabla[-1], "umbral", d)
    entrada = [limite, altura, len(tramos), len(objetivos)] + tabla[1:]
    entrada.extend(z for par in tramos for z in par)
    entrada.extend(sorted(objetivos))
    proceso = subprocess.run([str(programa.resolve())], check=True, text=True,
                             input=" ".join(map(str, entrada)) + "\n",
                             stdout=subprocess.PIPE)
    resto, llegadas = [], []
    filas = proceso.stdout.splitlines()
    for fila in filas[:-1]:
        tipo, *valores = fila.split()
        exige(tipo in ("A", "R"), "fila", fila)
        x, j, z, u = map(int, valores)
        exige(1 <= x <= limite + altura // 3 and 1 <= j <= altura,
              "límites", x, j)
        exige(visita(x, j) == (z, u, True), "llegada", x, j)
        (resto if tipo == "R" else llegadas).append((x, j, z, u))
    tipo, a, b, pasos = filas[-1].split()
    exige(tipo == "C" and int(a) + int(b) == limite and int(b) == len(resto),
          "totales", filas[-1])
    return resto, llegadas, int(pasos)


def mejor(meta, llegadas):
    n, d, y, w = meta
    candidatas = [(x, k, z, u) for x, k, z, u in llegadas if z == y and k <= d]
    exige(meta in candidatas, "falta origen", n)
    return max(candidatas, key=lambda a: (3**a[3] << (d - a[1]), -a[0]))


def control(archivo, limite, programa):
    ultimos, tramos = saltos(archivo, limite)
    objetivos = {y for n, d, y, w in ultimos}
    resto, llegadas, pasos = barrer(programa, limite, tramos, objetivos)
    for meta in ultimos:
        exige(mejor(meta, llegadas) == meta, "mínimo sin acreditar", meta)
    exige(len(resto) == len(set(resto)), "duplicados")
    for n, d, _, _ in resto:
        exige(d == next(k for tope, k in tramos if n <= tope), "plazo", n, d)
    metas = {y for n, d, y, w in resto}
    otros, rivales, total = barrer(programa, limite, tramos, metas)
    exige(otros == resto and total == pasos, "pasadas")
    print("orígenes", limite, "transiciones por pasada", pasos)
    print("mínimos confirmados", len(ultimos), "último", ultimos[-1][:2])
    print("descartes por firmeza", limite - len(resto), "por rival", len(resto))
    print("n d y w x k u")
    for meta in resto:
        n, d, y, w = meta
        x, k, z, u = mejor(meta, rivales)
        exige(z == y and k <= d and (3**u << (d - k), -x) > (3**w, -n),
              "rival", meta, x, k, u)
        print(n, d, y, w, x, k, u)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tabla", type=Path, required=True)
    p.add_argument("--limite", type=int, required=True)
    p.add_argument("--programa", type=Path, required=True)
    a = p.parse_args()
    control(a.tabla, a.limite, a.programa)
