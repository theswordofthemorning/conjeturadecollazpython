"""Codex B. Elige una columna con las mismas paridades y precisión absoluta 16."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys


def columna(x, z, j, w, b, primera, inicio=0):
    if b == 14:
        return 0
    # 2^j 3^(2+b) es el paso al terminar el prefijo escogido.
    # La elección es existencial, se detiene en la primera columna que sirve.
    for q in range(inicio, min(3**(14-b), 500)):
        a = x+(q*3**(b+2) << j)
        v = z+q*3**(w+b+2)
        if primera(a, j, v, w, 16)[0] > 16:
            return q
    raise ValueError((x, b, j, w))


def ampliar(op):
    sys.path.insert(0, str(op.cola.resolve()))
    from CodexBBandas import primera
    hist = Counter()
    with op.entradas.open() as a, op.salida.open("w") as salida, op.columnas.open("w") as c:
        print("tipo,id,b,nodo,q", file=c)
        for linea in a:
            tipo, ident, *otros = linea.split()
            b, n, x, j, z, w = map(int, otros)
            try:
                # En 144831 la primera columna libre, q=1, da coste >1.
                # Se intenta la siguiente y se verifica por el mismo procedimiento.
                inicio = 2 if (tipo, ident) == ('minimos', '144831') else 0
                q = columna(x, z, j, w, b, primera, inicio)
            except ValueError:
                print("Pendiente", tipo, ident, b, n, flush=True)
                hist[b, -1] += 1
                continue
            hist[b, q] += 1
            print(tipo, ident, b, n, q, sep=",", file=c)
            A = x+(q*3**(b+2) << j)
            Z = z+q*3**(w+b+2)
            print(tipo, ident, 14, n, A, j, Z, w, file=salida)
    print("Extensiones de columna", sorted(hist.items()))
    assert not any(q<0 for b,q in hist)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for opcion in ("entradas", "cola", "columnas", "salida"):
        p.add_argument("--"+opcion, type=Path, required=True)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    ampliar(p.parse_args())
