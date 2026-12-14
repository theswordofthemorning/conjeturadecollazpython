"""Reproducir las uniones con las dependencias de verificar_abc.py."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
from tempfile import TemporaryDirectory

from verificar_abc import AQUI, LEAN, MATHLIB, VERSION, fuentes, orden


NUEVOS = "ReducirUnion PrecioUnion AfinUnion CocienteUnion ClasesUnion EnlaceUnion EscalaUnion PotenciaUnion DosTramosABC NegativasUnion ParejasUnion CadenaUnion FasesUnion DosTramosVerificados".split()
LABORATORIO = "Salidas PuenteFases Copa TresUnos UnParRozier RozierDesdeABC".split()
FINAL = {"dos_periodos", "dos_con_enlace", "dos_referencias", "dos_fantasmas", "quince_fases"}


def recorte(nombre, inicio, fin):
    texto = (AQUI.parent / (nombre + ".lean")).read_text()
    i = texto.index(inicio)
    return texto[i:texto.index(fin, i)]


def preparar(carpeta):
    for modulo in LABORATORIO + NUEVOS:
        origen = AQUI.parent if modulo in LABORATORIO[:-1] else AQUI
        shutil.copyfile(origen / (modulo + ".lean"), carpeta / (modulo + ".lean"))
    shutil.copyfile(AQUI.parent / "ciclos/BaseGiros.lean", carpeta / "BaseGiros.lean")
    cabecera = "namespace CambiosFantasma\nopen Salidas TresUnos\nopen PuenteFases (F referencia)\n"
    negativa = recorte("CambiosFantasma", "def Sigue ", "def Parcial ")
    # Sólo dos nombres de lemas cambiaron en 4.34.1. Las definiciones se conservan.
    negativa = negativa.replace("if_pos", "ite_eq_left").replace("if_neg", "ite_eq_right")
    (carpeta / "BaseNegativa.lean").write_text(
        "import TresUnos\n" + cabecera + negativa + "end CambiosFantasma\n")
    (carpeta / "BaseLista.lean").write_text(
        "import BaseNegativa\n" + cabecera +
        recorte("PrecioFantasma", "structure Tramo ", "def cambios ") +
        "end CambiosFantasma\n" + recorte("CuentaCamaleonas", "namespace Camaleonas", "def cuenta ") +
        "end Camaleonas\n")


def compilar(carpeta, modulo):
    salida = subprocess.run(["lean", "-j1", "-o", modulo + ".olean", modulo + ".lean"],
                            cwd=carpeta, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    texto = salida.stdout
    if salida.returncode or re.search(r"warning:|error:|sorryAx|uses 'sorry'", texto):
        raise RuntimeError(modulo + "\n" + texto)
    if modulo in NUEVOS and "depends on axioms" not in texto:
        raise ValueError(modulo)
    for lista in re.findall(r"depends on axioms: \[([^\]]*)\]", texto):
        if set(lista.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
            raise ValueError(lista)
    if modulo == NUEVOS[-1]:
        vistos = set(re.findall(r"'Camaleonas.Uniones\.(\w+)' depends on axioms", texto))
        if vistos != FINAL:
            raise ValueError(vistos)
    return texto


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--trabajo", required=True, type=Path,
                   help="Instalación preparada con verificar_abc.py")
    p.add_argument("--repetir", action="store_true", help="Revisar también con leanchecker")
    args = p.parse_args()
    base = args.trabajo.resolve()
    os.chdir(base)
    os.environ.pop("LEAN_PATH", None)
    os.environ.update(ELAN_HOME=str(base / "elan"), ELAN_TOOLCHAIN=LEAN,
                      XDG_CACHE_HOME=str(base / "cache_local"), LEAN_NUM_THREADS="1")
    for directorio, esperado in [("indice", VERSION), ("mathlib", MATHLIB)]:
        if orden("git", "rev-parse", "HEAD", carpeta=directorio, leer=True).strip() != esperado:
            raise ValueError("Otra revisión en " + directorio)
    modulos = fuentes(False)
    for modulo in modulos:
        if not (base / "resultado" / (modulo.replace(".", "/") + ".olean")).is_file():
            raise ValueError("Falta " + modulo)
    version = orden("lean", "--version", leer=True)
    if "version 4.34.1," not in version:
        raise ValueError(version)
    ruta = orden("lake", "env", "printenv", "LEAN_PATH", carpeta="mathlib", leer=True).strip()
    with TemporaryDirectory() as nuevo:
        carpeta = Path(nuevo)
        preparar(carpeta)
        os.environ["LEAN_PATH"] = os.pathsep.join([nuevo, str(base / "resultado"), ruta])
        auxiliares = ["BaseGiros", "BaseNegativa", "BaseLista"]
        for modulo in LABORATORIO + auxiliares:
            compilar(carpeta, modulo)
        consultas = version + "".join(compilar(carpeta, m) for m in NUEVOS)
        if consultas != (AQUI / "axiomas_uniones.txt").read_text():
            raise ValueError("Cambió el texto de las consultas\n" + consultas)
        print(version.strip(), flush=True)
        print(len(NUEVOS), "módulos nuevos,", consultas.count("depends on axioms"),
              "consultas de axiomas y", len(FINAL), "conclusiones", flush=True)
        if args.repetir:
            orden("leanchecker", "-v", *auxiliares, *NUEVOS, carpeta=carpeta)


if __name__ == "__main__":
    principal()
