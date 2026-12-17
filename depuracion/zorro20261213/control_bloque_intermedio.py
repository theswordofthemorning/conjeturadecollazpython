"""Nueve pasos entre marcas y comprobación de las dos flechas separadas."""
import argparse

from control_cierre_techo import fuente
from control_emparejar_fuente import grafo, separar
from control_regreso_total import exigir, paso


def orbita(a):
    n, l, k = 512*a+6, 432*a+5, 729*a+9
    x = 27*n+20
    visitas = []
    bits = ""
    for i in range(1, 10):
        bits += str(x % 2)
        x = paso(x)
        if x % 27 == 20:
            visitas.append((i, x//27))
    exigir(visitas == [(5, l), (9, k)] and bits == "011011101", (a, visitas, bits))
    exigir(fuente(k) == 18*l+13 and l < n < k, (n, l, k))
    return n, k


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--grafo", type=int, required=True)
    args = parser.parse_args()
    if args.hasta < 0 or args.grafo < 9:
        parser.error("Se requiere un parámetro no negativo e índice del grafo desde 9")
    pares, entradas, cierres, _ = grafo(args.grafo, -1)
    exigir(not cierres, cierres[:5])
    cotejos = 0
    for a in range(args.hasta+1):
        n, k = orbita(a)
        if k <= args.grafo:
            exigir(pares[fuente(n)] != fuente(k), (a, n, k))
            cotejos += 1
    caminos, _ = separar(pares, entradas)
    casos = []
    for camino in caminos:
        mayor = camino[0]
        anterior = None
        for i, s in enumerate(camino[:-1]):
            c = s+1
            while c % 2 == 0:
                c = 3*(c//2)
            n = c//36
            if 24*n+17 <= mayor:
                continue
            if anterior is not None:
                j, v = anterior
                if v % 512 == 6:
                    exigir(n == 729*(v//512)+9 and i >= j+2, (v, n, i-j))
                    casos.append((camino[0], v, n, i-j-1))
            anterior = i, n
            mayor = 24*n+17
    print("Parámetros desde 0 hasta", args.hasta, "pares cotejados", cotejos)
    print("Índice final", args.grafo, "casos con ambos récords activos en cadenas", len(casos))
    print("Primeros casos por mínimo, índices y número de flechas intermedias", sorted(casos)[:5])


if __name__ == "__main__":
    main()
