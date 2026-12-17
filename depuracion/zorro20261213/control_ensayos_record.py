"""Éxitos entre los primeros récords del multiplicador antes de cruzar un umbral."""
import argparse
from collections import Counter
from math import comb

from control_regreso_total import exigir, paso


def hojas(h, a, b, r):
    """Pesos uniformes y auxiliares de los prefijos detenidos con r pruebas."""
    totales = Counter()

    def visitar(i, tres, cima, ensayos, aciertos):
        if tres*b >= a*2**i:
            exigir(ensayos == r, (i, tres, ensayos, r))
            totales[aciertos, "uniforme"] += 2**(h-i)
            totales[aciertos, "auxiliar"] += tres*4**(h-i)
            return
        if i == h or tres*b*3**(h-i) < a*2**h:
            return
        prueba = tres > cima and tres >= 3*2**i and ensayos < r
        cima = 2*max(tres, cima)
        visitar(i+1, 3*tres, cima, ensayos+prueba, aciertos)
        if not prueba:
            visitar(i+1, tres, cima, ensayos, aciertos)
        elif i+2 <= h:
            visitar(i+2, tres, 2*cima, ensayos+1, aciertos)
            visitar(i+2, 3*tres, 2*cima, ensayos+1, aciertos+1)

    visitar(0, 1, 0, 0, 0)
    return totales


def directo(h, a, b, r):
    """Recorrer los enteros, con un bit por paso y sin descartar ramas."""
    conteo = Counter()
    for x in range(2**h):
        y = x
        tres = 1
        record = 0
        ensayos = aciertos = 0
        for i in range(h+1):
            if tres*b >= a*2**i:
                exigir(ensayos == r, (x, h, i))
                conteo[aciertos] += 1
                break
            if tres > record and tres >= 3*2**i and ensayos < r:
                ensayos += 1
                aciertos += y % 4 == 2
            record = 2*max(tres, record)
            if y % 2:
                tres *= 3
            y = paso(y)
    return conteo


def revisar(h, r, hasta):
    a, b = 3**(r+1), 2**r
    tabla = hojas(h, a, b, r)
    otros = directo(h, a, b, r) if h <= hasta else None
    fila = []
    for k in range(r+1):
        u = tabla[k, "uniforme"]
        v = tabla[k, "auxiliar"]
        if otros is not None:
            exigir(otros[k] == u, (h, r, k, u, otros[k]))
        tope = comb(r, k)*3**k*13**(r-k)
        exigir(a*u*2**h <= b*v and 16**r*v <= tope*4**h, (h, r, k, u, v))
        fila.append(u)
    print(h, r, sum(fila), fila)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--anchos", type=int, nargs="+", required=True)
    parser.add_argument("--ensayos", type=int, nargs="+", required=True)
    parser.add_argument("--directo", type=int, required=True)
    args = parser.parse_args()
    if min(args.anchos+args.ensayos+[args.directo]) < 0:
        parser.error("Los parámetros deben ser naturales")
    print("h r cruces histograma_exactamente_k")
    for h in args.anchos:
        for r in args.ensayos:
            revisar(h, r, args.directo)


if __name__ == "__main__":
    main()
