"""Un voto por mínimo inicial. Conservar la altura y distinguir el apoyo de otros lados."""
import argparse
import json
from collections import Counter
from fractions import Fraction
from pathlib import Path

from control_persistencia import agregar, paso, valor
from control_regreso_total import exigir
from control_transicion import enteros, pares


def medir(datos, base, h, salida):
    H, L = 6*h//5, 2 << h
    altos = {w: (s, n) for s, w, _, n, *_ in enteros(base/f"base{h}") if L <= w < 2*L}
    despues = {s: w for s, w, *_ in enteros(base/f"plazo{h}")}
    raiz = pares(base/f"p{h}.raices")
    votos = {i: [] for i in range(3)}
    for v, s, K, _, propia, completa, fisicas, _, _ in enteros(datos/f"extremos{h}"):
        if v not in altos:
            continue
        origen, n = altos.pop(v)
        exigir(origen == s, (v, s))
        a = valor(v)
        fechas = []
        for j in range(K+1):
            if j >= 2 and a % 27 == 20:
                fechas.append(j)
            a = paso(a)
        exigir(len(fechas) == completa and fechas[propia-1] >= H+4, v)
        futuras = sum(i > H+2 for i in fechas[:propia])
        exigir(futuras == propia-fisicas and futuras >= 1, v)
        clase = 0 if n == 1 else 2 if propia < completa else 1
        votos[clase].append((futuras >= 2, despues[raiz[s]] < v))
    exigir(not altos, h)
    for clase, nombre in enumerate(("aislado", "iguales", "extra")):
        agregar(salida, "visitas_"+nombre, h, H, votos[clase])


def main():
    an = argparse.ArgumentParser()
    an.add_argument("datos", type=Path)
    an.add_argument("base", type=Path)
    an.add_argument("inicio", type=int)
    an.add_argument("fin", type=int)
    an.add_argument("cruce", type=Path)
    args = an.parse_args()
    salida = []
    for h in range(args.inicio, args.fin+1):
        medir(args.datos, args.base, h, salida)

    with args.cruce.open("w", encoding="ascii") as f:
        for fila in salida:
            print(json.dumps(fila, separators=(",", ":")), file=f)
    signos = Counter()
    print("h serie bajan_uno total_uno bajan_varios total_varios mayor_en_uno")
    for fila in salida:
        nombre = fila["serie"]
        n, m, b, a = (fila[k] for k in ("total", "formula", "copa", "ambas"))
        exigir(n > m > 0, fila)
        signo = int(Fraction(b-a, n-m) > Fraction(a, m))
        signos[nombre] += signo
        print(fila["indice"], nombre, b-a, n-m, a, m, signo)
    print("alturas", sorted(signos.items()))


if __name__ == "__main__":
    main()
