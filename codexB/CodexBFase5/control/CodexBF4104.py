"""Cruces de los testigos ya archivados. La opción --certificado vuelve a
validar las cotas completas originales en una carpeta temporal.
"""

import argparse
from collections import Counter
import csv
from functools import lru_cache
from io import StringIO
from pathlib import Path
import subprocess
import sys
import tempfile

BASE = Path(__file__).resolve().parents[1]
FASE = BASE.parents[1] / "depuracion/fase4_20261218"
ORIGEN = FASE / "evidencia/104.csv"


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def seguir(x, n):
    anterior = x
    precio = x
    for _ in range(n):
        anterior = x
        if x % 2:
            precio *= 3
        x = paso(x)
    return anterior, x, precio


@lru_cache(maxsize=None)
def inversa(d, y):
    if not d:
        return y, y
    p, a = inversa(d-1, 2*y)
    if y % 3 == 2:
        q, b = inversa(d-1, (2*y-1)//3)
        if 3*q < p:
            p, a = 3*q, b
    return p, a


def control_palabras(d, y):
    """Toda palabra de d entradas, invirtiendo el término afín."""
    mejor = (y << d, y << d)
    for bits in range(1 << d):
        coeficiente, constante = 1, 0
        for j in range(d):
            if bits & (1 << j):
                coeficiente *= 3
                constante = 3*constante + (1 << j)
        v = (y << d) - constante
        if v > 0 and v % coeficiente == 0:
            x = v // coeficiente
            _, z, precio = seguir(x, d)
            assert (z, precio) == (y, v)
            mejor = min(mejor, (v, x))
    return mejor


def contraste():
    # En 5 se abre una V sin pérdida. En 4075 gana la entrada par.
    for d, y in [(0, 5), (0, 16), (1, 8), (2, 4), (12, 4075), (13, 4075),
                 (12, 12226), (13, 6113), (14, 6113)]:
        p, a = inversa(d, y)
        assert control_palabras(d, y)[0] == p
        assert seguir(a, d)[1:] == (y, p)
    assert paso(16) == paso(5) == 8 and inversa(1, 8)[0] == 3*inversa(0, 5)[0]
    assert paso(4075) == paso(12226) == 6113
    assert inversa(13, 4075) == (33380181, 15263)
    assert inversa(13, 4075)[0] < 2*inversa(12, 4075)[0]
    assert inversa(13, 6113)[0] == inversa(12, 12226)[0] < 3*inversa(12, 4075)[0]


def cruces():
    salida = StringIO()
    writer = csv.writer(salida, lineterminator="\n")
    writer.writerow(["Q", "L", "n", "x", "x_mod3", "T_previo", "y", "rival",
                     "vertice_C", "T_y", "salto_grande", "mismo_y_dos_pasos"])
    filas = list(csv.DictReader(ORIGEN.read_text(encoding="utf-8").splitlines()))
    previo = None
    destinos = Counter()
    repite = []
    grandes = []
    limite = 0
    for fila in filas:
        q, fin, n, x, y, _ = map(int, fila.values())
        assert q == limite+1 <= fin
        limite = fin
        if n == 0:
            assert (q, fin, x, y) == (1, 9, 0, 0)
            continue
        assert x % 2 and 3*x < q
        a, z, _ = seguir(x, n)
        assert z == y and y >= 3 and paso(a) == y
        assert x % 3 != 2
        grande = 3*fin >= 8*q
        if grande:
            assert x % 3 == 0
            grandes.append((q, fin, x, y))
        if y % 2:
            rival = 3*y+1
            vertice = rival
        else:
            assert y % 6 == 4
            rival = (y-1)//3
            vertice = y
        assert rival != y and paso(rival) == paso(y)
        assert vertice == 2*paso(y) and vertice % 6 == 4
        destinos[y] += 1
        relevo = previo is not None and previo == (n-2, paso(paso(x)), y)
        if relevo:
            assert 3*x+1 == 4*previo[1]
            repite.append((previo[1], x, y))
        writer.writerow([q, fin, n, x, x % 3, a, y, rival, vertice, paso(y),
                         int(grande), int(relevo)])
        previo = n, x, y
    print(f"{sum(destinos.values())} filas con n>0. Repeticiones {dict(destinos)}", file=sys.stderr)
    print("Saltos con 3L≥8Q", grandes, file=sys.stderr)
    print("Dos pasos", repite, file=sys.stderr)
    return salida.getvalue()


def certificado():
    orden = [sys.executable, "-I", "-B", str(FASE / "control/verificarUmbral.py"),
             "--limite", "1048576", "--bajo", "2200000",
             "--entrada", str(FASE / "evidencia/cert104.json")]
    with tempfile.TemporaryDirectory(prefix="CodexBF4104-") as ruta:
        datos = subprocess.check_output(orden, cwd=ruta, text=True)
    assert datos == ORIGEN.read_text(encoding="utf-8")
    print("El verificador de F4-104 reproduce 104.csv", file=sys.stderr)


def principal():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--certificado", action="store_true")
    args = cli.parse_args()
    if not __debug__:
        raise ValueError("Hace falta ejecutar las comprobaciones")
    if args.certificado:
        certificado()
    contraste()
    sys.stdout.write(cruces())


if __name__ == "__main__":
    principal()
