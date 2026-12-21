"""Contraste del marco mediante conteo hacia delante y recuperación de los índices."""
import argparse
from collections import Counter
from csv import DictReader
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from CodexBMarco import PADRE, J, TRITOS, N, cuenta, representante


def probar(indices, tabla):
    c = Counter({16: 1})
    for j in range(17, J+1):
        nuevo = Counter()
        for w, v in c.items():
            for b in (0, 1):
                assert (3**(w+b) > 2**j) == (7863*(w+b) > 4961*j)
                if 7863*(w+b) > 4961*j:
                    nuevo[w+b] += v
        c = nuevo
    assert sum(c.values()) == cuenta(16, 16)
    with tabla.open() as f:
        filas = list(DictReader(f))
    numeros = [int(v) for v in indices.read_text().splitlines()]
    assert len(filas) == len(numeros) == N
    for k, fila in zip(numeros, filas, strict=True):
        x, destino, peso = representante(k)
        alto = ((x-PADRE)//589824) >> (J-16)
        w, rango, z = 0, 0, x
        for j in range(J):
            b = z%2
            if j >= 16 and b:
                rango += cuenta(j+1, w)
            w += b
            z = (3*z+1)//2 if b else z//2
            assert 7863*w > 4961*(j+1)
        assert rango*3**TRITOS+alto == k
        assert w == int(fila["peso389"]) == peso and z == destino
    print("Palabras por avance y retroceso", sum(c.values()))
    print("Índices recuperados", len(numeros), "distintos", len(set(numeros)))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--indices", type=Path, required=True)
    p.add_argument("--tabla", type=Path, required=True)
    op = p.parse_args()
    if not __debug__:
        p.error("Se necesitan comprobaciones activas")
    probar(op.indices, op.tabla)
