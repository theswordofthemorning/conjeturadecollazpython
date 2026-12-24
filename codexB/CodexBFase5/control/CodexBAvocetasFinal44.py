"""Avocetas. Reconstruye los últimos orígenes firmes de una tabla de bloques.

Para leer partes, escoger una altura donde cada parte conserva a lo sumo
un origen. Alternativamente se contrasta una lista explícita de testigos
con la cuenta global. Se calculan las órbitas al paso, sólo con enteros.
"""

import argparse
import csv
import sys
from pathlib import Path


def exige(h, *datos):
    if not h:
        raise ArithmeticError(datos)


def carga(f):
    with f.open(encoding="ascii") as tabla:
        filas = list(csv.DictReader(tabla))
    exige(bool(filas), f)
    return filas


def testigos(carpeta, partes, bits, altura):
    exige(partes > 0)
    for j in range(partes):
        ruta = carpeta / f"{j}.csv"
        filas = carga(ruta)
        fila = [v for v in filas if int(v["altura"]) == altura]
        if not fila:
            exige(int(filas[-1]["altura"]) < altura and int(filas[-1]["firmes"]) == 0, ruta)
            continue
        exige(len(fila) == 1 and int(fila[0]["bits"]) == bits, ruta)
        n = int(fila[0]["primero"] or 0)
        exige(int(fila[0]["firmes"]) == int(n != 0), "parte sin aislar", j)
        if n:
            yield n


def pasos(n, tope):
    """Incluye la visita del cruce y su peso acumulado."""
    x, w, p = n, 0, 1
    lista = [(x, w)]
    for i in range(1, tope+1):
        if x % 2:
            w += 1
            p *= 3
            x = 3*x+1
        x //= 2
        lista.append((x, w))
        cruce = p < (1 << i)
        exige(cruce == (x < n), "descenso", n, i)
        if cruce:
            return lista
    raise ArithmeticError(("no se vio el cruce", n))


def verifica(origenes, tabla, bits, altura):
    tope = int(tabla[-1]["altura"])
    exige(int(tabla[-1]["firmes"]) == 0 and len(origenes) == len(set(origenes)))
    exige(origenes and all(1 < n < 1 << bits for n in origenes))
    rutas = {n: pasos(n, tope) for n in sorted(origenes)}
    exige(all(len(v) > altura+1 for v in rutas.values()))
    exige(any(int(f["altura"]) == altura for f in tabla))
    for fila in tabla:
        i = int(fila["altura"])
        if i < altura:
            continue
        vivos = [n for n, v in rutas.items() if len(v) > i+1]
        exige(bits == int(fila["bits"]) and len(vivos) == int(fila["firmes"]), i)
        exige(min(vivos, default=0) == int(fila["primero"] or 0), i)
    return rutas


def encuentros(rutas):
    """Primer destino compartido con cada socio mayor antes o al cruzar."""
    datos = []
    for a, visita in rutas.items():
        for b, otra in rutas.items():
            if a >= b:
                continue
            fechas = {}
            for j, (x, _) in enumerate(otra):
                fechas.setdefault(x, j)
            for i, (x, u) in enumerate(visita):
                if x in fechas:
                    j = fechas[x]
                    datos.append((a, b, i, j, u, otra[j][1], x))
                    break
    return datos


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tabla", type=Path, required=True)
    p.add_argument("--altura", type=int, required=True)
    p.add_argument("--partes", type=int)
    modos = p.add_mutually_exclusive_group(required=True)
    modos.add_argument("--carpeta", type=Path)
    modos.add_argument("--origenes", type=Path)
    p.add_argument("--encuentros", action="store_true")
    a = p.parse_args()
    tabla = carga(a.tabla)
    bits = int(tabla[0]["bits"])
    if a.carpeta:
        exige(a.partes is not None)
        origenes = list(testigos(a.carpeta, a.partes, bits, a.altura))
    else:
        exige(a.partes is None)
        origenes = [int(f["origen"]) for f in carga(a.origenes)]
    rutas = verifica(origenes, tabla, bits, a.altura)
    w = csv.writer(sys.stdout, lineterminator="\n")
    if a.encuentros:
        w.writerow(("menor", "mayor", "fecha_menor", "fecha_mayor",
                    "peso_menor", "peso_mayor", "destino"))
        w.writerows(encuentros(rutas))
    else:
        w.writerow(("origen", "altura", "peso", "primer_cruce", "peso_cruce", "llegada"))
        for n, v in rutas.items():
            w.writerow((n, a.altura, v[a.altura][1], len(v)-1, v[-1][1], v[-1][0]))


if __name__ == "__main__":
    principal()
