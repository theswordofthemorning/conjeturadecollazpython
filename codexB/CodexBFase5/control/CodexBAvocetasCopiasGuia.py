"""Copias del comienzo del peso mínimo. Certificado, palabra literal y precio."""

import argparse
import csv
import importlib.util
from pathlib import Path


def lector():
    ruta = Path(__file__).with_name("CodexBAvocetasRetornos.py")
    spec = importlib.util.spec_from_file_location("retornos", ruta)
    f = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(f)
    return f


def salto(d):
    a, r, b, s = 1, 0, 1, 1
    while a <= d:
        if 3**(r+s) < 2**(a+b):
            a, r = a+b, r+s
        else:
            b, s = a+b, r+s
    return a, r, b, s


def prefijos(palabra):
    """En cada i, cuánto del prefijo se lee literalmente a partir de i."""
    n = len(palabra)
    z = [0] * n
    z[0] = n
    izq = der = 0
    for i in range(1, n):
        if i < der:
            z[i] = min(der-i, z[i-izq])
        while i+z[i] < n and palabra[z[i]] == palabra[i+z[i]]:
            z[i] += 1
        if i+z[i] > der:
            izq, der = i, i+z[i]
    return z


def fila(f, d, hasta, palabra, z):
    a, r, b, s = salto(d)
    f.exige(a*s == b*r + 1 and 0 < b < a and a-b <= d < a, d, a, b)
    f.exige(3**r < 2**a and 2**b < 3**s, d, r, s)
    f.exige(r >= s, d, r, s)
    ia, ib = 2**a, 3**r
    ca, cb = 3**(r-s), 2**(a-b)
    siguiente = primero = None
    cuenta = largos = cortos = 0
    for i, x, y, _ in f.fases(hasta):
        copia = z[i] >= d
        f.exige(copia == (ca*y < cb*x), d, i, copia)
        if i < 80 or i == hasta:
            f.exige(copia == (palabra[:d] == palabra[i:i+d]), d, i, "palabra")
        if not copia:
            continue
        if cuenta:
            f.exige(i == siguiente, d, i, siguiente)
            if cuenta == 1:
                primero = i
            if i-anterior == a:
                largos += 1
            else:
                cortos += 1
        cuenta += 1
        anterior = i
        siguiente = i + (a if ia*x <= ib*y else b)
    f.exige(siguiente > hasta and largos+cortos == cuenta-1, d, cuenta, siguiente)
    return dict(largo=d, a=a, r=r, b=b, s=s, desde=a-b, hasta=a-1, muestra=hasta,
                copias=cuenta, primera_positiva=primero, separacion_a=largos,
                separacion_b=cortos, bloque_con_retorno=d+1+a, bloque_directo=2*d)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, required=True)
    p.add_argument("--largos", type=int, nargs="+", required=True)
    p.add_argument("--salida", type=Path, required=True)
    op = p.parse_args()
    if op.hasta < 0 or min(op.largos) < 1:
        p.error("índice no negativo y largos positivos")
    f = lector()
    pesos = [m for _, _, _, m in f.fases(op.hasta + max(op.largos))]
    palabra = bytes(y-x for x, y in zip(pesos, pesos[1:]))
    z = prefijos(palabra)
    filas = [fila(f, d, op.hasta, palabra, z) for d in sorted(set(op.largos))]
    with op.salida.open("x", encoding="utf8", newline="") as g:
        salida = csv.DictWriter(g, fieldnames=filas[0].keys(), lineterminator="\n")
        salida.writeheader()
        salida.writerows(filas)


if __name__ == "__main__":
    main()
