"""Primeras siete rutas y preimágenes universales de la lista libre."""
import argparse
from collections import Counter

from control_regreso_total import exigir, hojas, paso
from reloj_terminales import extremo


def salida(n):
    d = 18*n+13
    t, j = extremo(d, True)
    return t, 1+j


def comprobar(n):
    t, k = salida(n)
    s, = hojas(16*n+11)
    x = s
    while x % 2:
        x = paso(x)
    exigir(paso(x) == 18*n+13 and t in hojas(paso(x)), (n, s, t, k))
    return s, t, k


def cortas(t):
    # Nombre, número de unidades, numerador y denominador de n.
    candidatos = [
        ("U", 1, t-13, 18), ("D", 2, 2*t-20, 27), ("V", 2, t-6, 9),
        ("DD", 3, 8*t-62, 81), ("DPR", 3, 2*t-6, 9),
        ("DV", 3, 4*t-18, 27), ("VD", 3, 4*t-19, 27),
    ]
    return [(a, k, p//q) for a, k, p, q in candidatos if p >= 0 and p % q == 0]


def revisar(hasta):
    entradas = {}
    for n in range(4*hasta//9+1):
        t, k = salida(n)
        if t <= hasta and k <= 3:
            exigir(t not in entradas, (n, t))
            entradas[t] = (n, k)
    rutas = Counter()
    universal = Counter()
    for t in range(2, hasta+1):
        if hojas(t) != {t}:
            continue
        opciones = cortas(t)
        exigir(len(opciones) <= 1 and bool(opciones) == (t in entradas), (t, opciones))
        if opciones:
            a, k, n = opciones[0]
            exigir(entradas[t] == (n, k) and comprobar(n)[1:] == (t, k), (n, t, k))
            rutas[a] += 1
        y = t if t % 3 == 0 else 2*t+1
        k = 5 if y == t else 6
        exigir(comprobar(4*y//3)[1:] == (t, k), (t, y, k))
        universal[k] += 1
    print("2 ≤ t ≤", hasta, "terminales", universal.total(),
          "con entrada hasta coste tres", len(entradas))
    print("rutas", sorted(rutas.items()), "construcción universal", sorted(universal.items()))
    print("colisión", comprobar(8), comprobar(11))
    exigir(comprobar(8)[1:] == (39, 3) and comprobar(11)[1:] == (39, 4), 39)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 2:
        parser.error("Se requiere hasta ≥ 2")
    revisar(args.hasta)


if __name__ == "__main__":
    main()
