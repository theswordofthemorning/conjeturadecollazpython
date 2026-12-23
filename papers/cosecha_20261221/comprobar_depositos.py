"""Coteja los tres recibos y sus materiales, sin escribir en disco."""
import argparse
import hashlib
import io
import json
import time
from http.client import IncompleteRead
from pathlib import Path
from urllib.error import HTTPError, URLError
from urllib.request import Request, urlopen
from zipfile import ZipFile

BASE = Path(__file__).resolve().parent
MATERIALES = ("plazos", "encuentros", "ganancia")


def exigir(ok, contexto):
    if not ok:
        raise ValueError(contexto)


def consultar(url, cabecera=None):
    peticion = Request(url, headers=cabecera or {})
    for intento in range(3):
        try:
            with urlopen(peticion, timeout=180) as respuesta:
                return respuesta.read()
        except HTTPError as error:
            if error.code not in (429, 500, 502, 503, 504) or intento == 2:
                raise
            pausa = error.headers.get("Retry-After", "")
        except (URLError, IncompleteRead, TimeoutError, ConnectionError):
            if intento == 2:
                raise
            pausa = ""
        time.sleep(int(pausa) if pausa.isdecimal() else 2 ** (intento + 1))


def comprobar_ficha(m, d):
    exigir(m["title"] == d["titulo"] and m["publication_date"] == d["fecha"], d["doi"])
    exigir(m["resource_type"]["id"] == "publication-preprint", d["doi"])
    exigir(str(m["version"]) == "1" and m["languages"][0]["id"] == "eng", d["doi"])
    exigir(len(m["creators"]) == 1, d["doi"])
    autor = m["creators"][0]["person_or_org"]
    exigir(autor["name"] == "Said Duran, Omar Javier", d["doi"])
    exigir(any(i["scheme"] == "orcid" and i["identifier"] == "0009-0009-1418-2558"
               for i in autor["identifiers"]), d["doi"])
    exigir("OpenAI Codex" in m["description"], d["doi"])
    exigir({r["id"] for r in m["rights"]} == {"cc-by-4.0", "apache-2.0"}, d["doi"])


def comparar_suplemento(datos, nombre, carpeta):
    prefijo = nombre.removesuffix(".zip") + "/"
    with ZipFile(io.BytesIO(datos)) as archivo:
        n = archivo.namelist()
        exigir(len(set(n)) == len(n), nombre)
        ruta = "SHA256SUMS.txt"
        tabla = archivo.read(prefijo+ruta)
        exigir((carpeta/ruta).read_bytes() == tabla, nombre)
        esperados = {prefijo+ruta}
        for linea in tabla.decode().splitlines():
            huella, clave = linea.split("  ", 1)
            exigir(not Path(clave).is_absolute() and ".." not in Path(clave).parts, clave)
            exigir(prefijo+clave not in esperados, clave)
            contenido = archivo.read(prefijo+clave)
            exigir(hashlib.sha256(contenido).hexdigest() == huella, clave)
            exigir((carpeta/clave).read_bytes() == contenido, clave)
            esperados.add(prefijo+clave)
        exigir(esperados == set(n), nombre)
    return len(esperados)-1


def verificar(tema, publico):
    carpeta = BASE/tema
    d = json.loads((carpeta/"deposito.json").read_text(encoding="utf-8"))
    m = json.loads((carpeta/"metadatos.json").read_text(encoding="utf-8"))["metadata"]
    exigir(d["registro"].isdigit() and d["doi"] == "10.5281/zenodo."+d["registro"], tema)
    exigir(d["acceso"] == "open" and d["estado"] == "published", tema)
    comprobar_ficha(m, d)
    exigir(len(d["archivos"]) == 2, tema)
    api = "https://zenodo.org/api/records/" + d["registro"]
    if publico:
        reg = json.loads(consultar(api, {"Accept": "application/vnd.inveniordm.v1+json"}))
        exigir(reg["is_published"] and reg["access"]["status"] == "open", tema)
        comprobar_ficha(reg["metadata"], d)
        exigir(reg["pids"]["doi"]["identifier"] == d["doi"], tema)
        exigir(reg["parent"]["pids"]["doi"]["identifier"] == d["concepto"], tema)
        exigir(set(reg["files"]["entries"]) == set(d["archivos"]), tema)
    tipos = set()
    for nombre, detalle in d["archivos"].items():
        exigir(Path(nombre).name == nombre, nombre)
        ruta = carpeta/nombre
        tipos.add(ruta.suffix)
        url = api+"/files/"+nombre+"/content"
        exigir(detalle["url"] == url and detalle["cotejado"], nombre)
        if publico:
            remoto = reg["files"]["entries"][nombre]
            exigir(remoto["checksum"] == "md5:"+detalle["md5"], nombre)
            datos = consultar(url)
            if ruta.exists():
                exigir(datos == ruta.read_bytes(), nombre)
        else:
            datos = ruta.read_bytes()
        exigir(len(datos) == detalle["bytes"], nombre)
        exigir(hashlib.md5(datos, usedforsecurity=False).hexdigest() == detalle["md5"], nombre)
        exigir(hashlib.sha256(datos).hexdigest() == detalle["sha256"], nombre)
        if ruta.suffix == ".zip":
            total = comparar_suplemento(datos, nombre, carpeta/"supplement")
    exigir(tipos == {".zip", ".pdf"}, tema)
    print(d["doi"], tema, "PDF y ZIP verificados,", total, "archivos internos más manifiesto")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--zenodo", action="store_true",
                        help="descargar también cada registro y sus archivos por HTTPS")
    parser.add_argument("--tema", choices=MATERIALES)
    op = parser.parse_args()
    for tema in [op.tema] if op.tema else MATERIALES:
        verificar(tema, op.zenodo)
