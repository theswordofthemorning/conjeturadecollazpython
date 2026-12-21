"""Comparar dos salidas locales de formal.py sin depender de su caché."""
from argparse import ArgumentParser
from pathlib import Path
import hashlib
import json
import re


def huella(archivo):
    return hashlib.sha256(archivo.read_bytes()).hexdigest()


def comprobar(primera, segunda):
    raiz = Path(__file__).resolve().parents[1]
    assert primera.resolve() != segunda.resolve()
    for nombre in ("axiomas.txt", "dependencias.csv", "modulos.csv", "minimos.csv",
                   "eval_pagos.csv", "fuentes.sha256"):
        carpeta = "banthia" if nombre == "fuentes.sha256" else "evidencia"
        esperado = raiz/carpeta/nombre
        assert (primera/nombre).read_bytes() == esperado.read_bytes() == (segunda/nombre).read_bytes()
        print(nombre, huella(esperado))
    claves = []
    for numero, carpeta in enumerate((primera, segunda), 1):
        marcas = sorted((carpeta/"log").glob("*.json"))
        assert len(marcas) == 430
        claves.append({})
        for archivo in marcas:
            nombre = archivo.stem
            control = json.loads(archivo.read_text())
            caminos = (carpeta/"local"/(nombre+".lean"), carpeta/"local"/(nombre+".olean"),
                       carpeta/"log"/(nombre+".log"))
            assert control[1:] == list(map(huella, caminos)), nombre
            claves[-1][nombre] = control[:2]
        print("Pasada", numero, len(marcas), "marcas de fuente, objeto y registro")
    assert claves[0] == claves[1]
    texto = (segunda/"axiomas.txt").read_text()
    axiomas = re.findall(r"depends on axioms: \[(.*?)\]", texto)
    assert "sorryAx" not in texto
    exentos = texto.count("does not depend on any axioms")
    assert len(axiomas)+exentos == 1961
    print("Consultas", len(axiomas)+exentos, "sin axiomas", exentos)
    usados = {s.strip() for fila in axiomas for s in fila.split(",")}
    assert usados == {"propext", "Classical.choice", "Quot.sound"}
    print("Sólo propext, Classical.choice y Quot.sound")
    a, b = (c/"local"/"pruebas.tsv" for c in (primera, segunda))
    assert a.read_bytes() == b.read_bytes()
    print("pruebas.tsv", len(b.read_bytes().splitlines()), "filas", huella(b))
    print("Fuentes externas", len((segunda/"fuentes.sha256").read_text().splitlines()))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--primera", type=Path, required=True)
    p.add_argument("--segunda", type=Path, required=True)
    op = p.parse_args()
    comprobar(op.primera, op.segunda)
