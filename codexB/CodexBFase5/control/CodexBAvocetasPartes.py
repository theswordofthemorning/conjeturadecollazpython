"""Comparar el mapa completo con partes de longitudes desiguales.

Los dos ejecutables usan los mismos parámetros de compilación con o sin
-DMAPA_DIRECTO. El segundo omite el atajo de las últimas 64 paridades.
"""

import argparse
import importlib.util
import subprocess
import tempfile
from pathlib import Path


def lector():
    ruta = Path(__file__).with_name("CodexBAvocetasMapas.py")
    spec = importlib.util.spec_from_file_location("lector", ruta)
    modulo = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(modulo)
    return modulo


def mapa(f, carpeta, ejecutable, base, h, i, j, hilos, paso, todas=False):
    nombre = carpeta / f"{base}-{h}-{i}-{j}-{hilos}-{paso}.txt"
    registro = nombre.with_suffix(".log")
    with registro.open("w", encoding="ascii") as log:
        subprocess.run([str(x) for x in (ejecutable, base, h, i, j, hilos, paso, nombre)],
                       check=True, stderr=log)
    parte = f.lee(nombre, completo=paso == 1, literal_todos=todas)
    amplios = f.controla_amplios(registro, parte[0])
    return parte, amplios


def prueba(f, carpeta, uno, dos, base, h, inicio, fin, divisiones, paso, todas):
    completo, especiales = mapa(f, carpeta, uno, base, h, inicio, fin, 1, paso, todas)
    trozos, grandes = [], []
    for i, k in zip([inicio] + divisiones, divisiones + [fin + 1], strict=True):
        parte, amplios = mapa(f, carpeta, dos, base, h, i, k - 1, 2, paso, todas)
        trozos.append(parte)
        grandes.extend(amplios)
    frente = trozos[0]
    for parte in trozos[1:]:
        frente = f.pega(frente, parte)
    cola = trozos[-1]
    for parte in reversed(trozos[:-1]):
        cola = f.pega(parte, cola)
    f.exige(frente == completo == cola and especiales == grandes, base, h, "partes")
    print(base, h, inicio, fin, "partes", len(trozos), "literales", completo[-1],
          "amplios", len(especiales), flush=True)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("rapido", type=Path)
    p.add_argument("directo", type=Path)
    a = p.parse_args()
    f = lector()
    casos = [(2, 13, 1, 8191, [2, 3, 1001, 4521, 8191], 1, True),
             (3, 8, 1, 13122, [2, 37, 40, 7777, 13122], 1, True),
             (2, 20, 1, 1048575, [3, 262145, 529010, 960008], 4093, True),
             (3, 19, 2272099777, 2272100179, [2272099951, 2272099952], 1, True),
             (2, 36, 27430504065, 27430767001, [27430504069, 27430610753], 997, True),
             (3, 22, 31334527001, 31334790037, [31334527007, 31334633389], 1009, True)]
    with tempfile.TemporaryDirectory() as d:
        for caso in casos:
            prueba(f, Path(d), a.rapido.resolve(), a.directo.resolve(), *caso)


if __name__ == "__main__":
    main()
