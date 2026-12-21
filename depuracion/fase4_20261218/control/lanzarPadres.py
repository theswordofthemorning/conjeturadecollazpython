"""Candidatos a un mismo corte para todos los padres. Cada ejecución lee una vía."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess
import sys


def recuento(archivo, programa, modo, bits, fecha):
    lista = [int(fila.split()[0]) for fila in archivo.read_text().splitlines()]
    assert len(lista) == len(set(lista)) == 6800
    assert all(1 < r < 589824 and r%2 != 0 for r in lista)
    for i, r in enumerate(lista, 1):
        orden = [programa.resolve(), str(r), str(bits), str(fecha)]
        if modo == "bifurca":
            orden.append("pendiente")
        salida = subprocess.check_output(orden, text=True)
        # Se deja una cabecera incluso si la fila no devuelve candidatos.
        print(r, len(salida.splitlines()))
        sys.stdout.write(salida)
        if i%200 == 0:
            print(modo, i, len(lista), file=sys.stderr, flush=True)
            sys.stdout.flush()


if __name__ == "__main__":
    arg = ArgumentParser(description=__doc__)
    arg.add_argument("--padres", required=True, type=Path)
    arg.add_argument("--programa", required=True, type=Path)
    arg.add_argument("--modo", required=True, choices=["bifurca", "bloques"])
    arg.add_argument("--bits", required=True, type=int)
    arg.add_argument("--fecha", required=True, type=int)
    op = arg.parse_args()
    assert 0 <= op.bits <= 40 and 16 <= op.fecha <= 8192
    recuento(op.padres, op.programa, op.modo, op.bits, op.fecha)
