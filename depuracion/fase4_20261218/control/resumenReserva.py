"""Indicadores por peso inicial de los primeros representantes de la reserva."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path


def agrupar(peso, filas):
    bajos = [(r["bajada"], r["padre"]) for r in filas]
    visitas = [(r["uno"], r["padre"]) for r in filas]
    bits = [r["bits"] for r in filas]
    print(peso, len(filas), min(bits), max(bits), *min(bajos), *max(bajos),
          sum(x for x, _ in bajos), *min(visitas), *max(visitas),
          sum(x for x, _ in visitas), sep=",")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--datos", type=Path, required=True)
    op = parser.parse_args()
    with op.datos.open(encoding="utf-8") as f:
        entradas = [{k: int(n) for k, n in fila.items()} for fila in DictReader(f)]
    assert len({r["padre"] for r in entradas}) == len(entradas) == 6800
    print("peso16,padres,bits_min,bits_max,bajada_min,padre1,bajada_max,padre2,"
          "suma_bajadas,uno_min,padre3,uno_max,padre4,suma_uno")
    for peso in range(11, 17):
        agrupar(peso, [r for r in entradas if r["peso16"] == peso])
    agrupar("todos", entradas)


if __name__ == "__main__":
    main()
