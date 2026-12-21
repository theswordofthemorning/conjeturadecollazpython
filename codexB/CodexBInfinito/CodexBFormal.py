"""Codex B. Compila las fuentes copiadas fuera del laboratorio y reproduce sus olean."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory


def fuentes(laboratorio):
    depuracion = laboratorio / "depuracion"
    yield depuracion / "raton20261212" / "Salidas.lean"
    yield depuracion / "zorro20261213" / "Reinicios.lean"
    fase = depuracion / "fase4_20261218" / "lean"
    for nombre in ("VueltaVecina", "GiroMinimo", "UnSigno", "FranjaPalabras",
                   "IntervaloVisita", "UltimoImpar", "PrecioLibre", "FinDeRacha",
                   "BandasLibres"):
        yield fase / (nombre + ".lean")
    yield Path(__file__).resolve().parent.parent / "CodexBGlobal" / "CodexBMinimo.lean"
    for nombre in ("CodexBCorteAlto.lean", "CodexBKraft.lean"):
        yield Path(__file__).resolve().with_name(nombre)


def verifica(laboratorio, trabajo):
    entorno = dict(os.environ, LEAN_PATH=str(trabajo))

    def ejecutar(*orden):
        p = subprocess.run(orden, env=entorno, cwd=trabajo, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode or "sorryAx" in p.stdout or "uses `sorry`" in p.stdout:
            raise RuntimeError(f"{orden}\n{p.stdout}")
        return p.stdout

    print(ejecutar("lean", "--version").strip(), flush=True)
    for fichero in fuentes(laboratorio):
        local = trabajo / fichero.name
        shutil.copyfile(fichero, local)
        nombre = local.stem
        digest = hashlib.sha256(local.read_bytes()).hexdigest()
        informe = ejecutar("lean", "-j2", "-s131072", "-DautoImplicit=false",
                           "-o", nombre + ".olean", local.name)
        if "replaying " + nombre not in ejecutar("leanchecker", "-v", nombre):
            raise RuntimeError("No se reprodujo " + nombre)
        print(nombre, "OK", digest, flush=True)
        if nombre.startswith("CodexB"):
            if "depends on axioms" not in informe:
                raise RuntimeError("Falta control de axiomas en " + nombre)
            print(informe.strip(), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--laboratorio", type=Path, required=True)
    p.add_argument("--temporal", type=Path, default=None)
    a = p.parse_args()
    with TemporaryDirectory(prefix="CodexBLean_", dir=a.temporal) as tmp:
        verifica(a.laboratorio.resolve(), Path(tmp).resolve())
