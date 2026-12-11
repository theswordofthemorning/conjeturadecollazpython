"""Primer encuentro físico con una unidad menor, a relojes libres y con cierre en 1."""
import argparse


def paso(x):
    return x // 2 if x % 2 == 0 else (3*x + 1) // 2


def encuentros(destinos, limite_pasos):
    # La trayectoria completa de 1 en el atajo es 1,2,1.
    vistos = {1: (1, 0), 2: (1, 1)}
    for p in range(2, max(destinos) + 1):
        if p % 3 == 0:
            continue
        tramo = []
        nuevos = set()
        x = p
        while x not in vistos:
            if x in nuevos or len(tramo) >= limite_pasos:
                raise RuntimeError(f"Tramo sin cierre certificado desde {p}.")
            nuevos.add(x)
            tramo.append(x)
            x = paso(x)
        if p in destinos:
            origen, reloj = vistos[x]
            yield p, len(tramo), sum(y % 2 == 0 for y in tramo), x, origen, reloj
        # La cola desde x ya está íntegramente representada.
        for j, y in enumerate(tramo):
            vistos[y] = p, j


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--destinos", nargs="+", type=int, required=True)
    parser.add_argument("--limite-pasos", type=int, required=True)
    datos = parser.parse_args()
    if any(p < 2 or p % 3 == 0 for p in datos.destinos) or datos.limite_pasos < 1:
        parser.error("Se requieren destinos ≥2 coprimos con tres y un límite positivo.")
    for fila in encuentros(set(datos.destinos), datos.limite_pasos):
        print(*fila)
