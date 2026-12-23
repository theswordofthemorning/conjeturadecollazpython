"""Control finito de las cadenas de L y los récords de la órbita de T.
Se comparan las etiquetas de dos algoritmos. Se contrasta la clasificación
por flechas con la clasificación por salidas reales de T a cada techo corto.
"""

import argparse
import csv
from pathlib import Path
import runpy
import sys


def atajo(x):
    return (x + 1 if x % 2 else 0) + x // 2


def cima(x):
    while x % 2:
        x = atajo(x)
    return x


def pie(p):
    # Otra lectura de la cima mediante valoración ternaria.
    t = p + 1
    dos = 1
    while t % 3 == 0:
        t //= 3
        dos *= 2
    return t * dos - 1


def salida(x, b):
    vistos = set()
    while x <= b:
        if x in vistos:
            return None
        vistos.add(x)
        x = atajo(x)
    return x


def clasificar(b, gastos, activos, comprobar):
    nodos = {x for x in range(1, b + 1, 2) if x % 3 != 2}
    flechas = {pie(h): x for x, h in gastos.items() if h <= b}
    assert len(flechas) == (b+4)//6
    assert set(flechas) == {x for x in nodos if cima(x) <= b}
    assert all(cima(pie(h)) == h for h in range(2, b + 1, 6))
    assert set(flechas.values()) <= nodos
    inicios = nodos.difference(flechas.values())
    if activos is not None:
        assert inicios == activos
    if comprobar:
        por_salida = {}
        for x in range(1, b + 1):
            e = salida(x, b)
            if e is not None:
                por_salida.setdefault(e, x)
        assert inicios == set(por_salida.values())
    quedan = nodos.copy()
    cadenas = {}
    for a in sorted(inicios):
        x = a
        camino = []
        while True:
            quedan.remove(x)
            camino.append(x)
            if x not in flechas:
                break
            x = flechas[x]
        assert all(y >= a for y in camino)
        e = salida(a, b)
        assert e is not None and cima(e) == cima(x) > b
        assert all(salida(y, b) == e for y in camino)
        if comprobar:
            assert por_salida[e] == a
        cadenas[a] = camino
    vueltas = {}
    for a in sorted(quedan):
        if a not in quedan:
            continue
        x = a
        camino = []
        while x in quedan:
            quedan.remove(x)
            camino.append(x)
            x = flechas[x]
        assert x == a
        p = max(map(cima, camino))
        assert p == cima(camino[-1]) == gastos[a]
        assert all(salida(y, p-1) == p for y in camino)
        if comprobar:
            for y in camino:
                cierres = [h for h in range(2, p + 1, 6)
                           if y < h and salida(y, h-1) == h
                           and salida(flechas[pie(h)], h-1) == h]
                assert min(cierres) == p
        vueltas[a] = camino
    assert not quedan
    assert sum(salida(v, cima(y)-1) == cima(y) for y, v in flechas.items()) == len(vueltas)
    assert sum(map(len, cadenas.values())) + sum(map(len, vueltas.values())) == len(nodos)
    return cadenas, vueltas


def ejemplos(tope, corto, seleccion):
    control = runpy.run_path(str(Path(__file__).with_name("CodexBTechos.py")))
    tabla = control["por_componentes"](tope)
    otra, _ = control["por_caminos"](tope, set())
    assert tabla == otra
    gastos, activos, ciclos = tabla
    for b in range(corto+1):
        clasificar(b, gastos, None, True)
    cadenas, vueltas = clasificar(tope, gastos, activos, False)
    print("Comprobación literal de todas las alturas de 0 a", corto, file=sys.stderr)
    print("Techo", tope, "cumbres de ciclos de T", sorted(ciclos), file=sys.stderr)
    print("Cadenas abiertas", len(cadenas), "vueltas completas en L", len(vueltas),
          "nombres en esas vueltas", sum(map(len, vueltas.values())), file=sys.stderr)
    escritor = csv.writer(sys.stdout, lineterminator="\n")
    escritor.writerow(["minimo_L", "largo_L", "paso_L", "origen", "cima", "fila",
                       "L", "es_record", "fecha_T_del_record"])
    for a in seleccion:
        if a not in vueltas:
            raise ValueError(f"{a} no es el mínimo de una vuelta completa a techo {tope}")
        camino = vueltas[a]
        marca = 0
        h = 0
        t = a
        for i, x in enumerate(camino):
            p = cima(x)
            record = p > marca
            fecha = ""
            if record:
                while t < p:
                    assert t <= marca or cima(t) == p
                    t = atajo(t)
                    h += 1
                assert t == p
                fecha, marca = h, p
            escritor.writerow([a, len(camino), i, x, p, p//2, camino[(i+1) % len(camino)],
                               int(record), fecha])


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--techo", default=125252, type=int)
    p.add_argument("--literal", default=240, type=int)
    p.add_argument("--ejemplos", nargs="+", type=int, default=[1, 3, 27, 39])
    a = p.parse_args()
    if not __debug__ or not 1 <= a.literal <= a.techo:
        raise ValueError("Se necesitan las comprobaciones y 1 ≤ literal ≤ techo")
    ejemplos(a.techo, a.literal, a.ejemplos)


if __name__ == "__main__":
    principal()
