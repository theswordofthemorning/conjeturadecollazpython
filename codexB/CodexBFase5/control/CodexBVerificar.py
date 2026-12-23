"""Recompila las dependencias necesarias y los Lean de B en una carpeta nueva.
Ejecutar con lake env y Mathlib v4.35.0-rc2. La salida por stdout es el recibo.
"""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
from zipfile import ZipFile

BASE = Path(__file__).resolve().parents[1]
SUPLEMENTO = BASE.parent / "CodexBPaperF4/CodexBSupplementF4.zip"
FASE4 = BASE.parents[1] / "depuracion/fase4_20261218/lean"
RESERVA = ("BandaPar", "RestarPar", "ReservaPar", "BordesPar", "FueraBordes", "PadrePar")
PERMITIDOS = {"propext", "Classical.choice", "Quot.sound"}
IMPORTS = re.compile(r"(?m)^\s*(?:(?:public|meta|private|all)\s+)*import\s+(?:all\s+)?([\w.]+)")


def huella(datos):
    return hashlib.sha256(datos).hexdigest()


def ejecutar(orden, carpeta, entorno):
    p = subprocess.run(orden, cwd=carpeta, env=entorno, text=True, stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT)
    if p.returncode or "sorryAx" in p.stdout or "uses 'sorry'" in p.stdout:
        raise RuntimeError(f"{orden}\n{p.stdout}")
    return p.stdout.strip()


def fuentes():
    with ZipFile(SUPLEMENTO) as archivo:
        grupo = {Path(r).stem: archivo.read(r) for r in archivo.namelist()
                 if re.fullmatch(r"CodexBSupplementF4/lean/\w+\.lean", r)}
    for nombre in RESERVA:
        fuente = (FASE4 / (nombre + ".lean")).read_bytes()
        # La selección mínima de Mathlib del suplemento omite estas dos
        # tácticas que la fase 4 recibía por otra dependencia.
        if nombre == "FueraBordes":
            fuente = b"import Mathlib.Tactic.IntervalCases\nimport Mathlib.Tactic.NormNum\n" + fuente
        if grupo.setdefault(nombre, fuente) != fuente:
            raise ValueError("Discrepancia con el suplemento en " + nombre)
    nuevos = {a.stem: a.read_bytes() for a in (BASE / "lean").glob("CodexB*.lean")}
    if not nuevos or nuevos.keys() & grupo.keys():
        raise ValueError("Faltan módulos de B o coinciden nombres con el suplemento")
    grupo.update(nuevos)
    orden = []
    vistos = set()

    def incluir(m):
        if m in orden:
            return
        if m in vistos:
            raise ValueError("Importación cíclica en " + m)
        vistos.add(m)
        datos = grupo[m].decode("utf-8")
        if re.search(r"\b(sorry|admit|sorryAx|native_decide|axiom)\b", datos):
            raise ValueError("Declaración no admitida en " + m)
        for nombre in IMPORTS.findall(datos):
            if nombre in grupo:
                incluir(nombre)
            elif nombre.split(".")[0] not in {"Mathlib", "Lean", "Batteries", "Std", "Init"}:
                raise ValueError(f"Importación no identificada {m} → {nombre}")
        orden.append(m)

    for modulo in sorted(nuevos):
        incluir(modulo)
    return {m: grupo[m] for m in orden}, set(nuevos)


def comprobar(carpeta):
    entradas, nuevos = fuentes()
    entorno = os.environ.copy()
    ruta = [str(Path(p).resolve()) for p in entorno.get("LEAN_PATH", "").split(os.pathsep) if p]
    entorno.update(LEAN_PATH=os.pathsep.join([str(carpeta)] + ruta),
                   LEAN_NUM_THREADS="1", LEAN_NAT_MAX_SIZE="268435456",
                   ELAN_TOOLCHAIN="leanprover/lean4:v4.35.0-rc2")
    version = ejecutar(["lean", "--version"], carpeta, entorno)
    if "4.35.0-rc2" not in version:
        raise RuntimeError(version)
    print(version)
    print("SHA-256 del suplemento", huella(SUPLEMENTO.read_bytes()))
    total = propias = 0
    for m, datos in entradas.items():
        (carpeta / (m + ".lean")).write_bytes(datos)
        salida = ejecutar(["lean", "-j1", "-s131072", "-DautoImplicit=false",
                           "-o", m + ".olean", m + ".lean"], carpeta, entorno)
        recibos = []
        for linea in salida.splitlines():
            if "depends on axioms:" in linea:
                nombres = linea.split("depends on axioms: [")[-1].rstrip("]").split(", ")
                if not set(nombres) <= PERMITIDOS:
                    raise RuntimeError(linea)
                recibos.append(linea)
            elif "does not depend on any axioms" in linea:
                recibos.append(linea)
        if not recibos or len(recibos) != len(re.findall(rb"(?m)^\s*#print axioms\b", datos)):
            raise RuntimeError("Cantidad de consultas inesperada en " + m + "\n" + salida)
        total += len(recibos)
        print(m, huella(datos), len(recibos), flush=True)
        if m in nuevos:
            if "warning:" in salida:
                raise RuntimeError(salida)
            replay = ejecutar(["leanchecker", "-v", m], carpeta, entorno)
            if "replaying " + m not in replay:
                raise RuntimeError(replay)
            print(replay)
            print(*recibos, sep="\n", flush=True)
            propias += len(recibos)
        print(m, "OK", file=sys.stderr, flush=True)
    reserva = len(set(RESERVA).intersection(entradas))
    print("Módulos del suplemento", len(entradas) - len(nuevos) - reserva)
    print("Módulos adicionales de la reserva de fase 4", reserva)
    print("Módulos de B en fase 5 con leanchecker", len(nuevos))
    print("Consultas de axiomas en fase 5", propias)
    print("Consultas de axiomas incluidas las dependencias", total)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--guardar", type=Path, help="Carpeta nueva para conservar fuentes y objetos")
    args = p.parse_args()
    if args.guardar:
        args.guardar.mkdir()
        comprobar(args.guardar.resolve())
    else:
        with tempfile.TemporaryDirectory(prefix="CodexBFase5-") as ruta:
            comprobar(Path(ruta).resolve())


if __name__ == "__main__":
    principal()
