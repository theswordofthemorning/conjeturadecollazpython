"""Primer descenso propio a partir de la fecha 16. Cálculo sin usar la tabla Lean."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path


def primer_descenso(n, hasta):
    x = n
    for j in range(1, hasta + 1):
        x = x // 2 if x % 2 == 0 else (3 * x + 1) // 2
        if j >= 16 and x < n:
            return j
    raise ValueError(n)


def contar(padres, periodos, hasta):
    lista = [int(fila.split()[0]) for fila in padres.read_text().splitlines()]
    assert len(lista) == len(set(lista)) == 6800 and 1 < min(lista) <= max(lista) < 589824
    histograma = Counter()
    for t in range(periodos):
        for r in lista:
            j = primer_descenso(r + 589824 * t, hasta)
            histograma[j] += 1
    assert sum(histograma.values()) == 6800 * periodos
    print("reloj,origenes")
    for j, cantidad in sorted(histograma.items()):
        print(j, cantidad, sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--periodos", type=int, required=True)
    p.add_argument("--hasta", type=int, required=True)
    contar(**vars(p.parse_args()))
