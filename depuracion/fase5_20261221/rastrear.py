"""Busca antecedentes de las tres preguntas de Omar en las fichas de Complex."""

from argparse import ArgumentParser
import json
from pathlib import Path
import re
import sqlite3
import unicodedata

RAIZ = Path(__file__).resolve().parents[2]
CARPETA = RAIZ / "depuracion/coherencia20260913"
TEMAS = {
    "uves": r"\b(uv[eé]s?|vortices?|vertices?|identitari\w*|confluencias?|gemel\w+|copa)\b|"
            r"clases? de reunion|toda progresion|todos los destinos|relojes (distintos|libres)|"
            r"dos (orbitas|ramas|progresiones|caminos)|sin (plazo|tope) comun",
    "franjas": r"densidad comun|masa positiva|ley del minimo|mismos? parametro\w*|"
               r"progresiones|cambio de escala|desfase|familias paralelas|"
               r"adyacentes|suma armonica|dos escalas|dos familias|dos niveles",
    "capas": r"prefij\w* (vivo|abierto)|sobreviv|superviv|criba|sin tope|"
             r"primer (hueco|parametro|representante)|menor (hueco|parametro|representante)|"
             r"arbol (comun|binario)|subarbol|signo pendiente|casillas? (plena|abierta)|"
             r"ramific\w*|prolongaci\w*|infinidad|escala\w*|cola de ceros",
}


def normalizar(frase):
    letras = unicodedata.normalize("NFD", frase.casefold())
    return "".join(c for c in letras if not unicodedata.combining(c))


def indice():
    mapa = json.loads((CARPETA / "mapa_investigacion.json").read_text(encoding="utf-8"))
    registro = json.loads((CARPETA / "registro.json").read_text(encoding="utf-8"))
    fichas = {a["clave"]: a for a in registro["altas"]}
    # Sólo las filas históricas, ya corregidas por el generador de la base.
    conexion = sqlite3.connect((RAIZ / "afirmaciones.db").as_uri() + "?mode=ro", uri=True)
    try:
        conexion.row_factory = sqlite3.Row
        consulta = ("SELECT id,enunciado,fichero,estado,notas FROM afirmaciones "
                    "WHERE id BETWEEN 1 AND ? ORDER BY id")
        for fila in conexion.execute(consulta, (registro["base_filas"],)):
            fichas[f"historica:{fila['id']}"] = dict(fila)
    finally:
        conexion.close()
    piezas = {}
    for pieza in mapa["piezas"]:
        for clave in pieza["afirmaciones"]:
            if clave in piezas:
                raise ValueError(f"Clave repetida en el mapa {clave}")
            piezas[clave] = pieza["id"]
    if piezas.keys() != fichas.keys():
        raise ValueError(f"Revisar claves {piezas.keys() ^ fichas.keys()}")
    return piezas, fichas


def buscar(fichas, patron):
    for clave, ficha in fichas.items():
        contenido = " ".join(ficha[c] or "" for c in ("enunciado", "notas"))
        if patron.search(normalizar(contenido)):
            yield clave


def principal():
    argumentos = ArgumentParser(description=__doc__)
    grupo = argumentos.add_mutually_exclusive_group()
    grupo.add_argument("--tema", choices=TEMAS)
    grupo.add_argument("--texto", help="Frase sin distinguir acentos ni mayúsculas")
    grupo.add_argument("--clave", help="Clave exacta del registro o historica:n")
    argumentos.add_argument("--detalle", action="store_true", help="Mostrar los enunciados y su fuente")
    opciones = argumentos.parse_args()
    piezas, fichas = indice()
    print(f"{len(fichas)} fichas cotejadas con {len(set(piezas.values()))} piezas con afirmaciones.")
    if opciones.clave:
        if opciones.clave not in fichas:
            argumentos.error("No figura esa clave en Complex")
        claves = [opciones.clave]
    elif opciones.tema or opciones.texto:
        patron = TEMAS[opciones.tema] if opciones.tema else re.escape(normalizar(opciones.texto))
        claves = list(buscar(fichas, re.compile(patron)))
    else:
        for tema, patron in TEMAS.items():
            claves = list(buscar(fichas, re.compile(patron)))
            print(tema, len(claves), "coincidencias")
        print("Los temas se solapan. Una coincidencia requiere revisar la fuente.")
        return
    for clave in claves:
        ficha = fichas[clave]
        print(piezas[clave], clave, ficha["estado"], sep="\t")
        if opciones.detalle or opciones.clave:
            print(ficha["enunciado"], ficha["fichero"], sep="\n")
    print(len(claves), "coincidencias")


if __name__ == "__main__":
    principal()
