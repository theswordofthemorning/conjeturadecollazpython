"""Amplía los índices del cálculo de Astra en un directorio local nuevo."""
import argparse
from pathlib import Path
import re


def preparar(control, destino, estados):
    destino.mkdir(exist_ok=False)
    for nombre in ("corteVecino.cpp", "directoAltura.cpp", "palabrasSigno.cpp"):
        texto = (control / nombre).read_text()
        if nombre != "palabrasSigno.cpp":
            assert len(re.findall(r"\b92\b", texto)) == (1 if nombre == "corteVecino.cpp" else 4)
            texto = re.sub(r"\b92\b", str(estados+2), texto)
        if nombre == "corteVecino.cpp":
            assert len(re.findall(r"\b90\b", texto)) == 5
            texto = re.sub(r"\b90\b", str(estados), texto)
        (destino / nombre).write_text(texto)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--control", type=Path, required=True)
    p.add_argument("--destino", type=Path, required=True)
    p.add_argument("--estados", type=int, required=True)
    op = p.parse_args()
    if not __debug__ or not 90 <= op.estados <= 1500:
        p.error("Se requieren entre 90 y 1500 estados y comprobaciones activas")
    preparar(op.control, op.destino, op.estados)
