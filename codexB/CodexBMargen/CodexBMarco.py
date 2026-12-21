"""Codex B. Muestreo del padre 262143, 373 bits y 14 tritos bajo el padre."""
from argparse import ArgumentParser
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import secrets

PADRE = 262143
N = 4096
TRITOS = 14
BITS = 373
J = 16+BITS


@lru_cache(maxsize=None)
def cuenta(j, w):
    if 3**w <= 2**j:
        return 0
    if j == J:
        return 1
    return cuenta(j+1, w)+cuenta(j+1, w+1)


def representante(indice):
    # Orden lexicográfico de la palabra de paridades, cero antes que uno.
    # Se corrige t bit a bit en el estado alcanzado. Tramo alto uniforme.
    i, q = divmod(indice, 3**TRITOS)
    x = PADRE
    w = 16
    z = 4*3**16-1
    assert 0 <= i < cuenta(16, 16)
    for j in range(16, J):
        c = cuenta(j+1, w)
        b = int(i >= c)
        i -= b*c
        if z%2 != b:
            x += 9 << j
            z += 3**(w+2)
        assert z%2 == b
        z = (z*(1+2*b)+b)//2
        w += b
    assert i == 0
    x += (9*q << J)
    z += 3**(w+2)*q
    return x, z, w


def generar(archivo):
    # Un sorteo por fila del producto con reemplazo. Se archiva cada índice.
    m = cuenta(16, 16)*3**TRITOS
    with archivo.open("x", encoding="ascii", newline="") as f:
        for _ in range(N):
            print(secrets.randbelow(m), file=f)
    print("Huella", sha256(archivo.read_bytes()).hexdigest())
    print("Palabras", cuenta(16, 16), "columnas por palabra", 3**TRITOS)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--sortear", type=Path, required=True)
    generar(p.parse_args().sortear)
