"""Enumeración sin selector y contraste de fechas con prioridad de R."""
import argparse
from collections import Counter

from control_extremos import extremo
from control_persistencia import fin, paso
from control_regreso_total import exigir, factor
from control_terceros import bajar


def revisar(x, cuenta):
    a = x
    marcas = {}
    for i in range(1025):
        if i >= 2 and a % 27 == 20:
            marcas[a] = i
        if a == 1:
            break
        a = paso(a)
    exigir(a == 1, x)
    primera = min(marcas.values(), default=None)
    finales = set()
    simples = set()
    for s, ruta in bajar(x):
        finales.add(s)
        cuenta["rutas"] += 1
        b = x
        prioridad = True
        for letra in ruta:
            if b % 3 == 2 and letra != "R":
                prioridad = False
            if letra == "R":
                b = (2*b-1)//3
            elif letra == "D":
                b = (3*b+1)//4
            else:
                b //= 2
        exigir(s == b, (x, ruta))
        if s != 1:
            n, resto = divmod(fin(s)-27, 36)
            exigir(n >= 0 and resto == 0, s)
            k = factor(s+1, 2)[0]
            j = k+2+len(ruta)+ruta.count("D")-2*ruta.count("R")
            exigir(marcas[27*n+20] == j, (x, ruta, s, j))
        else:
            j = None
        if prioridad:
            exigir(j == primera, (x, ruta, s))
            simples.add((s, j))
            cuenta["preferidas"] += 1
    exigir(simples == {extremo(x, False)}, x)
    clasificacion = {27*((fin(s)-27)//36)+20 for s in finales if s > 1}
    exigir(clasificacion == set(list(marcas)[:len(clasificacion)]), x)
    exigir(1 not in finales or clasificacion == marcas.keys(), x)
    cuenta["distintas"] += len(clasificacion)
    cuenta["sin_visita"] += int(not marcas)
    cuenta["con_uno"] += int(1 in finales)
    cuenta["varias"] += int(len(finales) > 1)


if __name__ == "__main__":
    an = argparse.ArgumentParser()
    an.add_argument("tope", type=int)
    args = an.parse_args()
    recuento = Counter()
    for x in range(1, args.tope+1):
        revisar(x, recuento)
    print(args.tope, sorted(recuento.items()))
