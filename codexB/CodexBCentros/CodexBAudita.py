"""Codex B. Rehace las progresiones y confirma S por la ventana grande de F4-269."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path
import sys


def datos(op):
    sys.path.insert(0, str(op.cola.resolve()))
    from CodexBVentanas import invertir
    indices = list(map(int, (op.margen/"CodexBIndices.txt").read_text().splitlines()))
    with (op.margen/"CodexBMuestra.csv").open() as f:
        for r in DictReader(f):
            if r["D"]=="0" and (r["L"]=="0" or r["R"]=="0"):
                i = int(r["fila"])
                x, z, w = invertir(indices[i-1], 0)
                yield ("muestra",i), (x, 14)
    with (op.evidencia/"racha"/"perfilRacha.csv").open() as f:
        nivel = {int(v["padre"]):int(v["finito"])-1 for v in DictReader(f)}
    with (op.evidencia/"minimos373.csv").open() as f:
        for r in DictReader(f):
            a, t = int(r["padre"]), int(r["t"])
            if nivel[a] >= 0:
                yield ("minimos",a), (a+589824*t, nivel[a])


def revisar(op):
    sys.path.insert(0, str(op.control.resolve()))
    from ventanaBandas import completar, recorrer, salto
    origen = dict(datos(op))
    recuento = Counter()
    assert len(origen) == 8018
    with op.columnas.open() as f, op.ampliadas.open() as g:
        for r, t in zip(DictReader(f),g,strict=True):
            tipo, i, b, n, x, j, v, w = t.split()
            i, b, n, x, j, v, w = map(int, (i, b, n, x, j, v, w))
            a, h = origen.pop((tipo, i))
            assert (tipo,i,h,n) == (r["tipo"],int(r["id"]),int(r["b"]),int(r["nodo"]))
            q = int(r["q"])
            assert b == 14 and 0 <= q < 3**(14-h)
            z, W = salto(a, 389)
            X, Z, P, J = completar(a,z,W,389,h+2,n)
            assert P == w and J == j and j == 388+n.bit_length()
            assert x == X+(q*3**(h+2) << j) and v == Z+q*3**(w+h+2)
            assert (x-a)%(3**(h+2)<<389) == 0
            assert 2**j < 3**w
            assert recorrer(x,v,w,j,16,14) is None
            recuento[tipo]+=1
    assert not origen
    print("Columnas auditadas con S en precisión absoluta 16", sorted(recuento.items()))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for opcion in ("control","evidencia","margen","cola","columnas","ampliadas"):
        p.add_argument("--"+opcion, type=Path, required=True)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    revisar(p.parse_args())
