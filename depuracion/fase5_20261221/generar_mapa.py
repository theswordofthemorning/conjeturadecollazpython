"""Genera el mapa de aportaciones solo desde las tablas de la fase 5."""

import argparse
import json
import re
from pathlib import Path

CARPETA = Path(__file__).resolve().parent
RAIZ = CARPETA.parent.parent
NOMBRE = "MapaDeAportacionesEInvestigaciones"
TEXTO = RAIZ / (NOMBRE + ".md")
SALIDA = RAIZ / (NOMBRE + ".html")
REGISTRO = RAIZ / "depuracion/coherencia20260913/registro.json"
ENLACE = re.compile(r"\[([^\]]+)\]\(([^)]+)\)")
TIPOS = {"Abre", "Usa", "Retoma", "Lectura"}


def revisar_enlaces(texto, claves, documento=TEXTO):
    titulos = {}
    for etiqueta, destino in ENLACE.findall(texto):
        archivo, _, ancla = destino.partition("#")
        ruta = (documento.parent / archivo).resolve() if archivo else documento
        if not ruta.is_relative_to(RAIZ) or (not ruta.is_file() and ruta != SALIDA):
            raise ValueError(f"Falta {etiqueta} en {destino}")
        if not ancla:
            continue
        if ruta == SALIDA:
            if ancla not in claves:
                raise ValueError(f"Investigación ausente en {destino}")
        elif ruta.suffix == ".md":
            if ruta not in titulos:
                cabeceras = re.findall(r"^#+ (.+)$", ruta.read_text(encoding="utf8"), re.M)
                titulos[ruta] = {
                    re.sub(r"[^\w -]", "", titulo.lower()).replace(" ", "-")
                    for titulo in cabeceras
                }
            if ancla not in titulos[ruta]:
                raise ValueError(f"Falta el encabezado de {destino}")


def fuentes(celda):
    datos = [{"nombre": texto, "ruta": ruta} for texto, ruta in ENLACE.findall(celda)]
    if not datos:
        raise ValueError(f"Falta una fuente en {celda}")
    return datos


def leer_mapa(texto):
    fases = []
    nodos = {}
    enlaces = []
    fase = None
    en_enlaces = False
    for linea in texto.splitlines():
        if linea.startswith("## "):
            en_enlaces = linea == "## Enlaces"
            titulo = re.fullmatch(r"## Fase (\d+) · (.+)", linea)
            fase = None
            if titulo:
                fase = {"id": int(titulo[1]), "nombre": titulo[2], "pregunta": ""}
                fases.append(fase)
        elif fase and linea.startswith("¿"):
            fase["pregunta"] = linea
        elif linea.startswith("| ") and (fase or en_enlaces):
            clave, nombre, aporte, limite, respaldo = [
                valor.strip() for valor in linea.strip("|").split("|")
            ]
            if clave in ("Clave", "De"):
                continue
            if en_enlaces:
                if aporte not in TIPOS:
                    raise ValueError(f"Tipo de enlace desconocido en {linea}")
                enlaces.append({"de": clave, "a": nombre, "tipo": aporte,
                                "motivo": limite, "fuente": fuentes(respaldo)[0]})
            else:
                if clave in nodos or not re.fullmatch("[a-z]+", clave):
                    raise ValueError(f"Revisar la clave {clave}")
                nodos[clave] = {"id": clave, "nombre": nombre, "fase": fase["id"],
                                "aporte": aporte, "limite": limite,
                                "respaldo": respaldo.split(" · ")[0],
                                "fuentes": fuentes(respaldo)}
    if [f["id"] for f in fases if f["pregunta"]] != [1, 2, 3, 4]:
        raise ValueError("Falta una fase o su pregunta")
    return {"fases": fases, "nodos": list(nodos.values()), "enlaces": enlaces}


def validar(mapa):
    fases = {n["id"]: n["fase"] for n in mapa["nodos"]}
    hijos = {clave: set() for clave in fases}
    for enlace in mapa["enlaces"]:
        de, a = enlace["de"], enlace["a"]
        if de not in fases or a not in fases or fases[de] > fases[a] or a in hijos[de]:
            raise ValueError(f"Revisar el enlace {de} → {a}")
        hijos[de].add(a)
    visitados = set()

    def visitar(clave, previos):
        if clave in previos:
            raise ValueError(f"El recorrido se cierra sobre {clave}")
        if clave not in visitados:
            for siguiente in hijos[clave]:
                visitar(siguiente, previos | {clave})
            visitados.add(clave)

    visitar("camino", set())
    if set(fases) != visitados:
        raise ValueError(f"Ramas sin recorrido {set(fases) - visitados}")


def incluir_afirmaciones(mapa):
    """Solo vincula enunciados por fichero idéntico, sin inferir dependencias."""
    registro = json.loads(REGISTRO.read_text(encoding="utf8"))
    mapa["version"] = registro["version"]
    por_archivo = {}
    for nodo in mapa["nodos"]:
        nodo["afirmaciones"] = []
        for ruta in {f["ruta"].split("#")[0] for f in nodo["fuentes"]}:
            por_archivo.setdefault(ruta, []).append(nodo)
    campos = ("clave", "fichero", "estado", "cuantificador", "enunciado", "fuente", "notas")
    for fila in registro["altas"]:
        for nodo in por_archivo.get(fila["fichero"], []):
            nodo["afirmaciones"].append({campo: fila[campo] for campo in campos})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--comprobar", action="store_true", help="Verifica la vista sin escribir")
    opciones = parser.parse_args()
    texto = TEXTO.read_text(encoding="utf8")
    mapa = leer_mapa(texto)
    validar(mapa)
    revisar_enlaces(texto, {n["id"] for n in mapa["nodos"]})
    incluir_afirmaciones(mapa)
    plantilla = (CARPETA / "plantilla.html").read_text(encoding="utf8")
    datos = json.dumps(mapa, ensure_ascii=False, indent=2).replace("<", "\\u003c")
    if plantilla.count("@@MAPA@@") != 1:
        raise ValueError("Revisar el lugar de los datos en la plantilla")
    vista = plantilla.replace("@@MAPA@@", datos)
    if opciones.comprobar:
        if SALIDA.read_bytes() != vista.encode("utf8"):
            raise SystemExit("Hace falta regenerar la vista")
    else:
        SALIDA.write_bytes(vista.encode("utf8"))
    claves = {a["clave"] for n in mapa["nodos"] for a in n["afirmaciones"]}
    print(f"Mapa comprobado. {len(mapa['nodos'])} investigaciones, "
          f"{len(mapa['enlaces'])} enlaces y {len(claves)} afirmaciones del registro.")


if __name__ == "__main__":
    main()
