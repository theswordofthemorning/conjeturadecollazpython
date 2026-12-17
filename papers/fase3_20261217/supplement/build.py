"""Build the supplied Lean modules in a fresh directory. Python 3.10+, Lean 4.32.2."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import shutil
import subprocess
import tempfile


def compilar(destino, procesos):
    raiz = Path(__file__).resolve().parent
    orden = (raiz / "order.txt").read_text(encoding="utf-8").splitlines()
    entorno = dict(os.environ, LEAN_PATH=str(destino))
    version = subprocess.check_output(["lean", "--version"], text=True, cwd=destino)
    if "version 4.32.2," not in version:
        raise RuntimeError(version)
    print(version.strip(), flush=True)
    tareas = {}

    def modulo(nombre, previos):
        for previa in previos:
            previa.result()
        salida = subprocess.run(
            ["lean", "-j1", "-o", nombre + ".olean", nombre + ".lean"],
            cwd=destino, env=entorno, text=True, stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT)
        if salida.returncode or "sorryAx" in salida.stdout or "uses 'sorry'" in salida.stdout:
            raise RuntimeError(nombre + "\n" + salida.stdout)
        return salida.stdout

    with ThreadPoolExecutor(max_workers=procesos) as ejecutor:
        for nombre in orden:
            lineas = (destino / (nombre + ".lean")).read_text(encoding="utf-8").splitlines()
            previos = [tareas[m] for l in lineas if l.startswith("import ")
                       for m in l.partition("--")[0].split()[1:]]
            tareas[nombre] = ejecutor.submit(modulo, nombre, previos)
        for nombre in orden:
            print(nombre, tareas[nombre].result(), sep="\n", end="", flush=True)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--jobs", type=int, default=2)
    args = opciones.parse_args()
    carpeta = Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory() as temporal:
        trabajo = Path(temporal) / "lean"
        shutil.copytree(carpeta / "lean", trabajo)
        shutil.copyfile(carpeta / "lean-toolchain", trabajo / "lean-toolchain")
        compilar(trabajo, args.jobs)
