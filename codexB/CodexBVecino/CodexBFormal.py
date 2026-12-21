"""Codex B. Reproduce los módulos del vecino en un directorio local temporal."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory


def fuentes(laboratorio, origen):
    d = laboratorio / "depuracion"
    yield d / "raton20261212" / "Salidas.lean"
    yield d / "zorro20261213" / "Reinicios.lean"
    yield d / "fase4_20261218" / "lean" / "VueltaVecina.lean"
    for m in ("CodexBDesfase", "CodexBEnlace", "CodexBTabla300", "CodexBCasilla"):
        yield origen / (m + ".lean")


def ejecutar(op, destino):
    origen = Path(__file__).resolve().parent
    entorno = os.environ.copy()
    bibliotecas = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"],
                                          cwd=op.mathlib, text=True).strip()
    entorno["LEAN_PATH"] = os.pathsep.join((str(destino), bibliotecas))
    entorno["ELAN_TOOLCHAIN"] = "leanprover/lean4:v4.35.0-rc2"

    def comando(*args):
        r = subprocess.run(args, cwd=destino, env=entorno, text=True, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT)
        if r.returncode or "sorryAx" in r.stdout or "uses `sorry`" in r.stdout:
            raise RuntimeError(f"{args}\n{r.stdout}")
        return r.stdout

    print(comando("lean", "--version").strip(), flush=True)
    referencia = comando(sys.executable, "-B", "-I", str(origen / "CodexBTabla.py"),
                         "--entrada", str(origen / "CodexB300.txt"), "--nombre", "CodexBTabla300")
    if referencia != (origen / "CodexBTabla300.lean").read_text():
        raise ValueError("La tabla de Lean no corresponde a las aristas del recuento")
    for p in fuentes(op.laboratorio, origen):
        src = destino / p.name
        shutil.copyfile(p, src)
        informe = comando("lean", "-j2", "-s131072", "-DautoImplicit=false",
                           "-o", p.stem + ".olean", src.name)
        if "replaying " + p.stem not in comando("leanchecker", "-v", p.stem):
            raise RuntimeError("Falta reproducción de " + p.stem)
        print(p.stem, "OK", hashlib.sha256(src.read_bytes()).hexdigest(), flush=True)
        if p.stem.startswith("CodexB"):
            if "depends on axioms" not in informe:
                raise RuntimeError("Faltan axiomas de " + p.stem)
            print(informe.strip(), flush=True)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--laboratorio", type=Path, required=True)
    p.add_argument("--mathlib", type=Path, required=True)
    p.add_argument("--temporal", type=Path)
    op = p.parse_args()
    with TemporaryDirectory(prefix="CodexBVecino_", dir=op.temporal) as tmp:
        ejecutar(op, Path(tmp).resolve())
