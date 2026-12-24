"""Codex B · R300. Regeneración de la tabla y verificación exacta.

Sin parámetros ocupa unos 8,6 GB de memoria y unos 4,7 GB en un
directorio temporal. --vector permite contrastar un archivo ya creado.
"""
import argparse
from hashlib import sha256
from pathlib import Path
from subprocess import run, DEVNULL
from tempfile import TemporaryDirectory

AQUI = Path(__file__).resolve().parent
FUENTE = AQUI.parents[2] / "depuracion/zorro20261213/iterar_conos.cpp"
CONTROL = AQUI / "CodexBContrasteFranja.cpp"
FIRMA = "6b8394ef76c46c577906861c750bed283b34faee9cf74676b2e435bf60bb2e93"


def compila(fuente, destino):
    run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
         str(fuente), "-o", str(destino)], check=True)


def ejecuta(vector, temporal):
    if vector is None:
        genera = temporal / "genera"
        vector = temporal / "vector.bin"
        compila(FUENTE, genera)
        run([str(genera), "20", "4751659", "12912955", "24264030",
             "86", "16384", str(vector)], check=True, stdout=DEVNULL)
    firma = sha256()
    with vector.open("rb") as datos:
        for parte in iter(lambda: datos.read(1 << 20), b""):
            firma.update(parte)
    if firma.hexdigest() != FIRMA:
        raise ValueError("El vector difiere de la reproducción de nivel 20")
    print("SHA-256 del vector", firma.hexdigest(), flush=True)
    for p, q, abc in ((91, 100, (4751659, 12912955, 24264030)),
                      (41, 45, (4744345, 12908828, 24274964))):
        for (a, b), e in zip(((1, 4), (3, 4), (3, 2)), abc):
            f = (1 << (24*q))*a**p
            if not e**q*b**p <= f < (e+1)**q*b**p:
                raise ArithmeticError("Peso incorrecto")
    exe = temporal / "coteja"
    compila(CONTROL, exe)
    run([str(exe), str(vector)], check=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--vector", type=Path)
    with TemporaryDirectory(prefix="CodexBConosFranja-") as ruta:
        ejecuta(parser.parse_args().vector, Path(ruta))

