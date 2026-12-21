"""Codex B. Cotejo por inversión de palabras y ventana de Astra, F4-269 y F4-270."""
from argparse import ArgumentParser
from csv import writer
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import sys


@lru_cache(maxsize=None)
def orden(j, w):
    if 3**w < 1 << j:
        return 0
    if j == 389:
        return 1
    return orden(j+1, w+1)+orden(j+1, w)


def invertir(indice, alto):
    ordenado, t = divmod(indice, 3**14)
    w, c = 16, 3**16-2**16
    for j in range(16, 389):
        menos = orden(j+1, w)
        if ordenado >= menos:
            w += 1
            c = 3*c+(1 << j)
            ordenado -= menos
    assert not ordenado and w >= 246
    tres = 3**w
    # 2^389 Z = 3^w x + c. Primero el cilindro binario, luego el padre módulo 9.
    r = -c*pow(tres, -1, 2**389) % (1 << 389)
    x0 = r+(((262143-r)*pow(2**389, -1, 9) % 9) << 389)
    assert x0 % 589824 == 262143 and 0 < x0 < (9 << 389)
    x = x0+(9*(t+3**14*alto) << 389)
    z, resto = divmod(tres*x+c, 2**389)
    assert not resto
    return x, z, w


def verificar(op):
    sys.path.insert(0, str(op.control.resolve()))
    from ventanaBandas import recorrer
    indices = list(map(int, op.indices.read_text().splitlines()))
    altas = list(map(int, op.altas.read_text().splitlines()))
    assert len(indices) == len(altas) == 4096
    with op.salida.open("w", encoding="ascii", newline="") as f:
        filas = writer(f, lineterminator="\n")
        filas.writerow(("i", "w", "exceso", "d", "h", "atras"))
        for i, (a, b) in enumerate(zip(indices, altas), 1):
            x, z, w = invertir(a, b)
            v = recorrer(x, z, w, 389, 256, 14)
            if v:
                p, d, h, _, y = v
                q = ((z+1) << d)//3**p
                filas.writerow((i, w, p-w, d, h, q-y))
            else:
                filas.writerow((i, w, 257, 0, 0, 0))
    h = sha256(op.salida.read_bytes()).hexdigest()
    print("Huella por ventanas", h)
    assert op.salida.read_bytes() == op.referencia.read_bytes()
    print("Coinciden las 4096 filas")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("indices", "altas", "control", "salida", "referencia"):
        p.add_argument("--"+nombre, type=Path, required=True)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    verificar(p.parse_args())
