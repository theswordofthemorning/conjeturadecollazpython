"""Contraste sin recorrer la cola del selector."""
import argparse
from pathlib import Path

from control_persistencia import fin, hoja
from control_regreso_total import exigir


def sucesor(s):
    if s == 1:
        return 1
    n, r = divmod(fin(s)-27, 36)
    exigir(n >= 0 and r == 0 and hoja(16*n+11) == s, s)
    return hoja(18*n+13)


def consultar(d, h):
    consultas = set()
    for linea in (d/f"base{h}").read_text().splitlines():
        s, _, _, _, _, _, _, a, _ = map(int, linea.split())
        consultas.update((s, sucesor(s), a, sucesor(a)))
    with (d/f"consultas{h}").open("w", encoding="ascii") as archivo:
        for t in sorted(consultas):
            print(t, file=archivo)


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("directorio", type=Path)
    analizador.add_argument("altura", type=int, choices=range(13, 22))
    opciones = analizador.parse_args()
    consultar(opciones.directorio, opciones.altura)
