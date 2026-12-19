"""Cierre de constantes del proyecto a partir de LeerPruebas.lean, sin Mathlib ni Lean."""

import argparse
import csv
from collections import Counter, deque
from pathlib import Path


VISITA = "CollatzLocal.Descent.Record.visits_565"
PADRES = "QuinceMenos.reduccion"
CRUCE = "Raices.familias559"

RAICES = [
    VISITA, "CollatzLocal.Descent.Record.visits_640",
    "CollatzLocal.Descent.Record.ordinary_640",
    "CollatzLocal.Descent.Record.sufficient_weight",
    "CollatzLocal.Descent.stable_density",
    "CollatzLocal.Descent.Record.ledger_orthogonal",
    "CollatzLocal.Descent.meet_above", "CollatzLocal.Descent.first_landing",
    "CollatzLocal.Descent.fixed_cutoff", "CollatzLocal.controlled_descent",
    "CollatzLocal.Narrow.cutoff_density", "CollatzLocal.Ceiling.cost_of_escape",
    "IgualdadIdentitaria.ley_salvo_abiertas",
    "IgualdadIdentitaria.collatz_iff_ley_en_abiertas",
    PADRES, "Cota.reduce", "Auditoria.criterio_padre",
    "Raices.pendiente", "Raices.reducir", "Raices.tope", "Tramos.visita559",
    CRUCE, "Raices.familias640", "Raices.exacta", "Raices.alcance",
]


def leer(archivo):
    datos = {}
    with archivo.open(encoding="utf-8", newline="") as entrada:
        filas = csv.reader(entrada, delimiter="\t", quoting=csv.QUOTE_NONE)
        for modulo, nombre, tipo, *hijos in filas:
            if nombre in datos or tipo not in ("teorema", "otro"):
                raise ValueError((modulo, nombre, tipo))
            datos[nombre] = (modulo, tipo, sorted(filter(None, hijos)))
    for nombre, (_, _, hijos) in datos.items():
        for hijo in hijos:
            if hijo not in datos:
                raise ValueError((nombre, hijo))
    return datos


def explorar(datos, inicio):
    camino = {inicio: None}
    cola = deque([inicio])
    while cola:
        x = cola.popleft()
        for y in datos[x][2]:
            if y not in camino:
                camino[y] = x
                cola.append(y)
    return camino


def ruta(datos, inicio, fin):
    camino = explorar(datos, inicio)
    if fin not in datos:
        raise KeyError(fin)
    if fin not in camino:
        raise ValueError(f"{fin} está fuera del cierre de {inicio}")
    pasos = []
    actual = fin
    while actual:
        pasos.append(actual)
        actual = camino[actual]
    for nombre in reversed(pasos):
        print(datos[nombre][0], nombre, sep="\t")


def escribir(archivo, filas):
    with archivo.open("w", encoding="utf-8", newline="") as salida:
        csv.writer(salida, lineterminator="\n").writerows(filas)


def informes(datos, directorio):
    cierres = {r: set(explorar(datos, r)) for r in RAICES}
    if cierres[PADRES] & cierres[VISITA]:
        raise ValueError("Se esperaba independencia de las dos rutas originales")
    if not {"QuinceMenos.salvo_pendientes",
            "CollatzLocal.Descent.Record.ledger_orthogonal"} <= cierres[CRUCE]:
        raise ValueError("Falta una de las dos premisas del cruce")
    filas = [("resultado", "modulos", "constantes", "teoremas", "con_visita565",
              "con_reduccion6800", "con_familias559")]
    for raiz, cierre in cierres.items():
        modulos = {datos[x][0] for x in cierre}
        pruebas = sum(datos[x][1] == "teorema" for x in cierre)
        filas.append((raiz, len(modulos), len(cierre), pruebas,
                      *(len(cierre & cierres[r]) for r in (VISITA, PADRES, CRUCE))))
    directorio.mkdir(parents=True, exist_ok=True)
    escribir(directorio / "dependencias.csv", filas)
    elegidas = (VISITA, PADRES, CRUCE, "CollatzLocal.Descent.Record.sufficient_weight",
                "CollatzLocal.Descent.meet_above", "Auditoria.criterio_padre")
    conteos = [Counter(datos[x][0] for x in cierres[r]) for r in elegidas]
    filas = [("modulo", *elegidas)]
    for m in sorted(set().union(*conteos)):
        filas.append((m, *(c[m] for c in conteos)))
    escribir(directorio / "modulos.csv", filas)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--terminos", required=True, type=Path)
    opciones = p.add_mutually_exclusive_group(required=True)
    opciones.add_argument("--destino", type=Path)
    opciones.add_argument("--ruta", nargs=2, metavar=("INICIO", "FIN"))
    args = p.parse_args()
    datos = leer(args.terminos)
    if args.ruta:
        ruta(datos, *args.ruta)
    else:
        informes(datos, args.destino)


if __name__ == "__main__":
    principal()
