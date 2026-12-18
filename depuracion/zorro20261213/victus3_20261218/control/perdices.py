"""Compila en un temporal el cierre local de Perdices y el nuevo argumento de precios."""
from argparse import ArgumentParser
from pathlib import Path
import os
import re
import shutil
import sys
import subprocess


def cierre(raiz, carpeta):
    carpetas = {"Ocelotas": "cst20260930", "Casa": "casa20261004",
                "Perdices": "perdices20261007"}
    fuentes = {}

    def incluir(modulo):
        if modulo.startswith("Mathlib") or modulo in fuentes:
            return
        carpeta = next(v for k, v in carpetas.items() if modulo.startswith(k))
        ruta = raiz / "depuracion" / carpeta / (modulo+".lean")
        for linea in re.findall(r"^import (.+)$", ruta.read_text(), re.MULTILINE):
            for nombre in linea.split():
                incluir(nombre)
        fuentes[modulo] = ruta

    incluir("PerdicesColisiones")
    assert len(fuentes) == 23
    incluir("PerdicesMinimos")
    assert len(fuentes) == 25
    for nombre in ("Permanencia", "PesoPadres"):
        fuentes[nombre] = carpeta/(nombre+".lean")
    return fuentes


def compilar(raiz, destino, carpeta, previos):
    entorno = raiz / "depuracion/gao20260920/formal"
    rutas = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=entorno, text=True)
    variables = dict(os.environ, LEAN_PATH=os.pathsep.join([str(destino), rutas.strip(), str(previos)]))
    destino.mkdir(exist_ok=True, parents=True)
    version = subprocess.check_output(["lean", "--version"], cwd=destino, env=variables, text=True)
    assert "4.32.2" in version
    print(version.strip(), flush=True)
    for nombre, archivo in cierre(raiz, carpeta).items():
        shutil.copyfile(archivo, destino/archivo.name)
        opciones = ["-DautoImplicit=false"] if archivo.parent == carpeta else []
        resultado = subprocess.run(["lean", "-j2", "-s", "131072", *opciones, "-o", nombre+".olean", archivo.name],
                                   cwd=destino, env=variables, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (destino/(nombre+".log")).write_text(resultado.stdout)
        if resultado.returncode or re.search(r"sorryAx|uses .sorry.|ofReduceBool|error:", resultado.stdout):
            print(resultado.stdout)
            raise RuntimeError(nombre)
        print(nombre, flush=True, file=sys.stderr)
        if archivo.parent == carpeta:
            print(resultado.stdout, end="")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--raiz", required=True, type=Path)
    p.add_argument("--destino", required=True, type=Path)
    p.add_argument("--carpeta", required=True, type=Path)
    p.add_argument("--previos", required=True, type=Path)
    compilar(**{k: v.resolve() for k,v in vars(p.parse_args()).items()})
