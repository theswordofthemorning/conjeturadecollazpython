"""Prepara fuentes Lean de la fase 3 en una carpeta nueva, sin cachés anteriores."""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import sys


ZORRO = Path(__file__).resolve().parent
RATON = ZORRO.parent / "raton20261212"


def generar_tablas(salida):
    def ejecutar(programa, *argumentos):
        return subprocess.run(
            [sys.executable, "-B", str(programa), *argumentos],
            cwd=programa.parent, check=True, stdout=subprocess.PIPE,
            text=True, encoding="utf-8").stdout

    doce = ejecutar(RATON / "banda_doce.py", "768", "--lean",
                    salida / "BandaDoce.lean", "--impares", salida / "BandaSeis.lean")
    if doce != (RATON / "evidencia_banda_doce.txt").read_text(encoding="utf-8"):
        raise ValueError("La tabla de banda no coincide con la evidencia.")
    ejecutar(ZORRO / "banda_once.py", "--ruta", ZORRO,
             "--destino", salida / "TablaOnce.lean")
    ejecutar(ZORRO / "fallo_menor.py", "--archivo", "fallo_menor_20261216.txt",
             "--destino", salida / "TablaMenor.lean")


def preparar(salida, objetivos):
    salida.mkdir(parents=True, exist_ok=False)
    generar_tablas(salida)
    orden = {}
    pendientes = set()

    def visitar(nombre):
        if nombre in orden:
            return
        if not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", nombre):
            raise ValueError(f"Se esperaba un nombre de módulo simple, recibido {nombre!r}")
        if nombre in pendientes:
            raise ValueError(f"Importación circular en {nombre}")
        pendientes.add(nombre)
        if nombre == "TablasCargaCola":
            subprocess.run([sys.executable, "-B", str(ZORRO / "control_cola_lazos.py"),
                            "--destino", str(salida / "TablasCargaCola.lean")],
                           check=True, stdout=subprocess.PIPE)
        if nombre == "TablasColaLazos":
            from tablas_cola_lazos import generar as generar_cola
            generar_cola(salida / "TablasColaLazos.lean")
        if nombre == "TablasLazos":
            from tablas_lazos import preparar as preparar_lazos
            preparar_lazos(ZORRO / "caminos_lazos_20261217.txt",
                           ZORRO / "bandas_lazos_20261217.txt", salida / "TablasLazos.lean", False)
        archivo = nombre + ".lean"
        # TramoComun y SalidaExacta tienen homónimos en Ratón.
        for carpeta in (salida, ZORRO, RATON):
            fuente = carpeta / archivo
            if fuente.is_file():
                break
        else:
            raise FileNotFoundError(archivo)
        for linea in fuente.read_text(encoding="utf-8").splitlines():
            if linea.startswith("import "):
                for modulo in linea.partition("--")[0].split()[1:]:
                    visitar(modulo)
        if carpeta != salida:
            shutil.copyfile(fuente, salida / archivo)
        pendientes.remove(nombre)
        orden[nombre] = None

    for objetivo in objetivos:
        visitar(objetivo)
    (salida / "orden.txt").write_text("".join(n + "\n" for n in orden), encoding="utf-8")
    print(f"{len(orden)} módulos en {salida}")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--salida", type=Path, required=True, help="Carpeta nueva de trabajo")
    opciones.add_argument("modulos", nargs="+", help="Objetivos del Zorro sin extensión .lean")
    argumentos = opciones.parse_args()
    preparar(argumentos.salida.resolve(), argumentos.modulos)
