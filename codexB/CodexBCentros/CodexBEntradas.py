"""Codex B. Salidas a bandas libres de los mínimos F4-271 y de la muestra."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path
import sys


def leer(ruta):
    with ruta.open() as f:
        for r in DictReader(f):
            yield {k: int(v) for k,v in r.items()}


def llevar(x, n):
    z, w = x, 0
    for _ in range(n):
        b = z & 1
        z = (z*3**b+b)//2
        w += b
    return z, w


def alzar(x, j, u, nodo):
    z, w = llevar(x, j)
    for b in map(int, bin(nodo)[3:]):
        if z%2 != b:
            x += 3**u << j
            z += 3**(w+u)
        assert z%2 == b
        j += 1
        z = (z*3**b+b)//2
        w += b
    assert llevar(x, j) == (z, w)
    return x, j, z, w


def minimos(e, primera):
    perfil = {r["padre"]: r["finito"] for r in leer(e/"racha"/"perfilRacha.csv")}
    datos = {(r["padre"], r["nodo"]): (r["nivel"], r["w"]) for r in leer(e/"salidas"/"ventanas.csv")}
    excepciones = {r["padre"]: r["codigo"] for r in leer(e/"salidas"/"minimos.csv")}
    for r in leer(e/"minimos373.csv"):
        p = r["padre"]
        b = perfil[p]-1
        if b < 0:
            continue
        n = excepciones.get(p, 1)
        x = p+589824*r["t"]
        assert r["origen"] == x and b <= 14
        a, j, z, w = alzar(x, 389, b+2, n)
        k, wt = datos[p, n]
        assert k > b and w == wt
        assert 3**w > 1 << j and primera(a, j, z, w, b+2)[0] == b+3
        yield p, b, n, a, j, z, w


def muestra(m, primera):
    sys.path.insert(0, str(m.resolve()))
    from CodexBMarco import representante
    indices = list(map(int, (m/"CodexBIndices.txt").read_text().splitlines()))
    for r in leer(m/"CodexBMuestra.csv"):
        if r["D"] or (r["L"] and r["R"]):
            continue
        i = r["fila"]
        x, _, _ = representante(indices[i-1])
        for n in range(1, 64):
            a, j, z, w = alzar(x, 389, 16, n)
            if 3**w > 1 << j and primera(a, j, z, w, 16)[0] == 17:
                yield i, 14, n, a, j, z, w
                break
        else:
            n = 4*((1 << 417)-1)+int(r["L"])
            a, j, z, w = alzar(x, 389, 16, n)
            assert j == 807 and 3**w > 1 << j and primera(a, j, z, w, 16)[0] == 17
            yield i, 14, n, a, j, z, w


def hacer(op):
    sys.path.insert(0, str(op.cola.resolve()))
    from CodexBBandas import primera
    with op.salida.open("w") as f:
        for tipo, tabla, esperado in (("minimos", minimos(op.evidencia, primera), 6142),
                                     ("muestra", muestra(op.margen, primera), 1876)):
            h = Counter()
            for p, b, n, x, j, z, w in tabla:
                print(tipo, p, b, n, x, j, z, w, file=f)
                h[b, n] += 1
            print(tipo, sum(h.values()), sorted(h.items()), flush=True)
            assert sum(h.values()) == esperado


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for opcion in ("evidencia", "cola", "margen", "salida"):
        p.add_argument("--"+opcion, type=Path, required=True)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    hacer(p.parse_args())
