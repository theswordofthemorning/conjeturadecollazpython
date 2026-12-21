"""Consulta local por nivel, nombre, pieza de Complex o clave del registro."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import unicodedata

AQUI = Path(__file__).resolve().parent
RAIZ = AQUI.parents[1]
MAPA = AQUI.parent/"coherencia20260913"/"mapa_investigacion.json"
NIVELES = ("Cajón", "Casa", "Barrio", "Ciudad", "Planeta", "Especie")


def sin_tildes(texto):
    letras = unicodedata.normalize("NFD", texto.casefold())
    return "".join(c for c in letras if not unicodedata.combining(c))


def leer(ruta):
    return json.loads(ruta.read_text(encoding="utf-8"))


def asignadas(ficha):
    return ficha["piezas"] or [ficha["dentro_de"]]


def validar(fichas, piezas):
    enlace = Counter(id_ for f in fichas for id_ in f["piezas"])
    previas = {i for i in piezas if not i.startswith("fase4")}
    assert set(enlace) == previas, sorted(set(enlace) ^ previas)
    assert all(n == 1 for n in enlace.values())
    for f in fichas:
        assert 0 <= f["nivel"] <= 5 and f["fase"] in (1, 2, 3)
        assert f["resultado"] and f["hipotesis"] and f["estado"]
        assert all(i in previas for i in asignadas(f))
        assert (RAIZ/f["fuente"].split("#")[0]).is_file(), f["fuente"]
    claves = {c for p in previas for c in piezas[p]["afirmaciones"]}
    print(f"{len(fichas)} fichas. {len(previas)} piezas anteriores y {len(claves)} claves de Complex.")
    assert len(previas) == 587 and len(claves) == 2977
    assert presentar(fichas) == (AQUI/"METODOS.md").read_text(encoding="utf-8")


def presentar(fichas):
    lineas = [
        "# Métodos de las tres primeras fases",
        "",
        "[Fase 4](../../FASE_4_NIVELES_DE_ABSTRACCION.md) · [Resultados nuevos](BALANCE.md) · "
        "[Complex](../mapa20261011/MapaDependenciasComplex.html) · [Datos de las fichas](fichas.json)",
        "",
        "El número de fase indica el antecedente principal. La fase 1 reúne la búsqueda de fórmulas y las rutas previas a Ratón. "
        "La 2 se centra en la copa. La 3 las compara sobre los mismos orígenes. "
        "El estado se refiere a la conclusión de la fila. Las variantes conservan el de su propia ficha.",
        "",
        "Se puede pedir sólo una tarjeta desde esta carpeta. Por ejemplo, "
        "`python3 -B metodos.py --buscar \"Tres Cimas\"`, `--pieza zorro_cimas` o `--clave zorro_cruce_corte46`. "
        "La [consulta](metodos.py) abre el mapa completo sólo al buscar una pieza, una clave o al verificar el índice.",
        "",
        " · ".join(f"[{j} {n}](#{j}-{n.lower()})" for j, n in enumerate(NIVELES)),
    ]
    for nivel, nombre in enumerate(NIVELES):
        lineas += ["", f"## {nivel} {nombre}", "",
                   "| Fase y fuente | Qué hace | Estado e hipótesis |", "| --- | --- | --- |"]
        for f in fichas:
            if nivel != f["nivel"]:
                continue
            lineas.append(f'| {f["fase"]} · [{f["metodo"]}](../../{f["fuente"]}) '
                          f'| {f["resultado"]} | **{f["estado"]}**. {f["hipotesis"]} |')
    return "\n".join(lineas)+"\n"


def consulta(op):
    fichas = leer(AQUI/"fichas.json")
    if op.tabla:
        print(presentar(fichas), end="")
        return
    piezas = None
    if op.comprobar or op.pieza or op.clave:
        piezas = {p["id"]: p for p in leer(op.mapa)["piezas"]}
    if op.comprobar:
        return validar(fichas, piezas)
    if op.nivel is None and not any((op.buscar, op.pieza, op.clave)):
        for n, nombre in enumerate(NIVELES):
            print(n, nombre, sum(f["nivel"] == n for f in fichas), "fichas")
        return
    halladas = 0
    for f in fichas:
        if op.nivel is not None and f["nivel"] != op.nivel:
            continue
        if op.buscar and sin_tildes(op.buscar) not in sin_tildes(" ".join(
                [f["metodo"], f["resultado"], f["hipotesis"], *asignadas(f)])):
            continue
        if op.pieza and op.pieza not in asignadas(f):
            continue
        if op.clave and not any(op.clave in piezas[i]["afirmaciones"] for i in asignadas(f)):
            continue
        if halladas:
            print()
        halladas += 1
        print(f["nivel"], NIVELES[f["nivel"]], "· Fase", f["fase"], "·", f["metodo"])
        print(f["estado"], f["resultado"], f["hipotesis"], sep=" · ")
        print(f["fuente"])
        if piezas is not None:
            for id_ in asignadas(f):
                pieza = piezas[id_]
                if op.pieza and id_ != op.pieza or op.clave and op.clave not in pieza["afirmaciones"]:
                    continue
                print(id_, pieza["situacion"], pieza["titulo"], sep=" · ")
                print(pieza["resumen"], pieza["limite"])
                if pieza["fuentes"]:
                    print(pieza["fuentes"][0])
    if not halladas:
        raise SystemExit("No hay una ficha de fases 1 a 3 con esos datos")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--mapa", type=Path, default=MAPA)
    p.add_argument("--nivel", type=int, choices=range(6))
    p.add_argument("--buscar")
    p.add_argument("--pieza")
    p.add_argument("--clave")
    p.add_argument("--tabla", action="store_true")
    p.add_argument("--comprobar", action="store_true")
    consulta(p.parse_args())
