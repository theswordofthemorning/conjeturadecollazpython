"""Avocetas. Contraste de los cierres con los primeros orígenes y los récords.

En --directo se calcula desde cero cada conjunto de primeras fechas mediante
capas simultáneas. En --tabla se comparan las cuatro columnas de ganadores
de Vence con Elegida tras retirar la excepción del 1. Son cálculos externos.
"""

import argparse
import csv
import subprocess
from functools import reduce
from operator import xor
from pathlib import Path


def exige(prueba, *contexto):
    if not prueba:
        raise ValueError(contexto)


def paso(n):
    return n + (n + 1) // 2 if n % 2 else n // 2


def obtiene(programa, limite, plazo, factor, modo, bases=()):
    r = subprocess.run([str(programa.resolve()), str(limite), str(plazo), str(factor),
                        modo, *map(str, bases)], check=True, capture_output=True, text=True)
    return [{k: int(v) for k, v in f.items()} for f in csv.DictReader(r.stdout.splitlines())]


def por_capas(L):
    todos = capa = set(range(1, L+1))
    ultimo = L
    d = 0
    while capa:
        previo = capa
        capa = {paso(x) for x in previo} - todos
        exige(len(capa) <= len(previo), "crecimiento", L, d)
        ultimo = len(previo)
        todos = todos | capa
        d += 1
    return d, len(todos), max(todos), ultimo


def literal(limite, plazo):
    # El test de socio compara las primeras visitas de un camino completo
    # hasta su primera repetición con las de todos los orígenes menores.
    visitas = {}
    peores = 0
    costes = 0
    plazo_enlaces = 0
    perdidas = [0, 0]
    for n in range(1, limite+1):
        y = n
        camino = {}
        while y not in camino:
            exige(len(camino) < plazo, "tope", n)
            camino[y] = len(camino)
            y = paso(y)
        peores = max(peores, len(camino))
        if n > 1:
            perdido = min((j for x, j in camino.items()
                           if x in visitas and visitas[x] <= j), default=None)
            exige(perdido is not None, "la órbita no pasó el ensayo", n)
            enlace = min(j for x, j in camino.items() if x in visitas)
            plazo_enlaces = max(plazo_enlaces, enlace)
            perdidas.append(perdido)
            costes += perdido
        for x, j in camino.items():
            visitas[x] = min(visitas.get(x, j), j)
        if n == 1:
            continue
        d, C, mayor, ultimos = por_capas(n)
        exige(d == max(visitas.values())+1 and C == len(visitas), "capas", n)
        yield dict(L=n, perdida=perdidas[n], cierre=d, franja=max(perdidas[2*n//3+1:]),
                   todos=max(perdidas), vuelta=peores, cardinal=C, maximo=mayor,
                   mejoras=costes+2-C, ultimos=ultimos, enlace=enlace, plazo_enlaces=plazo_enlaces)


def resume(datos):
    for d in range(datos[-1]["vuelta"]+1):
        c = [f["L"] for f in datos if f["cierre"] == d]
        u = [f["L"] for f in datos if f["franja"] == d]
        v = [f["L"] for f in datos if f["perdida"] > d]
        fila = dict(d=d, cierres=len(c), primer_cierre=min(c, default=0),
                    ultimo_cierre=max(c, default=0), franjas=len(u),
                    primera_franja=min(u, default=0), ultima_franja=max(u, default=0),
                    ganan=len(v), minimo=min(v, default=0), suma=sum(v), xor=reduce(xor, v, 0))
        for clave in ("cierre", "franja", "todos", "vuelta"):
            fila["hasta_" + clave] = max((f["L"] for f in datos if f[clave] <= d), default=0)
        w = [f["L"] for f in datos if f["enlace"] > d]
        fila.update(esperan=len(w), primero_libre=min(w, default=0),
                    hasta_enlace=max((f["L"] for f in datos if f["plazo_enlaces"] <= d),
                                     default=0))
        yield fila


def directo(ejecutable, limite, plazo):
    exige(2 <= limite <= 5000, "contraste pequeño entre 2 y 5000")
    valores = list(literal(limite, plazo))
    resumen = list(resume(valores))
    for factor in (0, 2, 8):
        for modo, esperados in (("intervalos", valores), ("fechas", resumen)):
            fichas = obtiene(ejecutable, limite, plazo, factor, modo)
            exige(len(fichas) == len(esperados), "longitud", modo, factor)
            for a, b in zip(fichas, esperados):
                exige(a == b, "contraste", modo, factor, a, b)
    print(f"Coinciden {len(valores)} intervalos y {len(resumen)} fechas con tres particiones")


def recintos(programa, tabla, plazo):
    with tabla.open(encoding="ascii") as f:
        filas = [{k: int(v) for k, v in a.items()} for a in csv.DictReader(f)]
    limites = [f["L"] for f in filas]
    datos = obtiene(programa, max(limites), plazo, 2, "intervalos", limites)
    exige(len(datos) == len(filas), "recintos incompletos")
    claves = dict(L="L", cierre="primer_cierre", franja="plazo_franja",
                  todos="plazo_todos_los_mayores_que_uno", vuelta="primera_vuelta_comun",
                  cardinal="cardinal", maximo="maximo")
    for a, b in zip(datos, filas):
        exige(b["M"] == 2*a["L"]//3, "extremos")
        exige(all(a[k] == b[v] for k, v in claves.items()), "recintos", a, b)
    print(f"Coinciden {len(datos)} recintos por dos métodos")


def cotejo(tabla, indices, limite, muestras):
    with tabla.open(encoding="ascii") as f:
        filas = [{k: int(v) for k, v in a.items()} for a in csv.DictReader(f)]
    with indices.open(encoding="ascii") as f:
        otras = list(csv.DictReader(f))
    exige(len(filas) > len(otras) >= 2, "fechas")
    exige([a["d"] for a in filas] == list(range(len(filas))), "orden")
    exige(sum(a["cierres"] for a in filas) == sum(a["franjas"] for a in filas)
          == filas[0]["ganan"] == limite-1, "cobertura")
    for i, (a, b) in enumerate(zip(filas[1:], otras), 1):
        exige(i == int(b["d"]), "fecha", i)
        # En d=1 se incluye el 1 en Elegida. Desde d=2 sólo en Vence.
        uno = int(i == 1)
        v = (a["ganan"]+uno, 1 if uno else a["minimo"], a["suma"]+uno, a["xor"] ^ uno)
        e = tuple(int(b[k] or 0) for k in ("cantidad", "minimo", "suma_indices", "xor_indices"))
        exige(v == e, "Vence y Elegida", i, v, e)
    exige(all(a["ganan"] == 0 for a in filas[len(otras):]), "cierre de la serie")
    for k in ("hasta_cierre", "hasta_franja", "hasta_todos", "hasta_vuelta", "hasta_enlace"):
        exige(filas[-1][k] == limite, "extremo", k)
        exige(all(u[k] <= v[k] for u, v in zip(filas, filas[1:])), k)
    for a in filas[1:]:
        exige(a["hasta_enlace"] == a["hasta_todos"] and
              a["primero_libre"] == a["minimo"] and
              a["esperan"] <= a["ganan"], "primer ganador", a["d"])
    exige(filas[0]["minimo"] == 2 and filas[0]["primero_libre"] == 3, "corte cero")
    if muestras:
        with muestras.open(encoding="ascii") as f:
            puntos = [{k: int(v) for k, v in a.items()} for a in csv.DictReader(f)]
        exige(puntos and puntos[-1]["L"] == limite, "muestras")
        for a in puntos:
            for fecha, extremo in (("cierre", "hasta_cierre"), ("franja", "hasta_franja"),
                                   ("todos", "hasta_todos"), ("vuelta", "hasta_vuelta"),
                                   ("plazo_enlaces", "hasta_enlace")):
                exige(filas[a[fecha]][extremo] >= a["L"], "muestra", a["L"], fecha)
        final = puntos[-1]
        exige(final["cardinal"] == sum(a["esperan"] for a in filas)+2, "cardinal")
        exige(final["cardinal"]+final["mejoras"] ==
              sum(a["ganan"] for a in filas)+2, "mejoras")
    print(f"Coinciden cantidad, mínimo, suma y xor en {len(otras)} pisos para L={limite}")
    print(f"Coincide el primer ganador con ambos relojes en las {len(filas)-1} fechas positivas")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--ejecutable", type=Path)
    p.add_argument("--directo", type=int)
    p.add_argument("--plazo", type=int)
    p.add_argument("--recintos", type=Path)
    p.add_argument("--tabla", type=Path)
    p.add_argument("--indices", type=Path)
    p.add_argument("--muestras", type=Path)
    p.add_argument("--limite", type=int)
    a = p.parse_args()
    exige(a.directo or a.recintos or a.tabla, "falta modo")
    if a.directo or a.recintos:
        exige(a.ejecutable and a.plazo, "faltan --ejecutable y --plazo")
        if a.directo:
            directo(a.ejecutable, a.directo, a.plazo)
        if a.recintos:
            recintos(a.ejecutable, a.recintos, a.plazo)
    if a.tabla:
        exige(a.indices and a.limite, "faltan --indices y --limite")
        cotejo(a.tabla, a.indices, a.limite, a.muestras)


if __name__ == "__main__":
    main()
