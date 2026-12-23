"""Codex B · Catálogo de inversiones en un enlace de 45.

La reducción a impares <640 está en CodexBImparAntesDeInvertir.corta.
Se conserva cada par de fechas, quitando sólo la cola común inmediata.
Los autoencuentros se orientan por la desigualdad estricta de pendientes.
--tabla da los registros. --contraste recompila y coteja el árbol literal.
"""
import argparse
from collections import Counter
import csv
from functools import lru_cache
from io import StringIO
from pathlib import Path
import runpy
import subprocess
import tempfile

R = runpy.run_path(str(Path(__file__).with_name("CodexBRelevos.py")))
M, W, T, entradas, traza = (R[k] for k in ("M", "W", "T", "entradas", "traza"))
PLAZO = 45
CABECERA = "a,b,i,j,p,q,previo_a,previo_b,z"


def metas():
    zs = set()
    for m in range(1, 640, 2):
        x = m
        for _ in range(PLAZO):
            x = T(x)
            zs.add(x)
    return zs


@lru_cache(maxsize=1)
def calcula():
    hallados = []
    n = 0
    centros = metas()
    for z in sorted(centros):
        ramas = []
        for k, x in entradas(z, 0, PLAZO):
            assert x > 0 and x % M in W and 0 <= k <= PLAZO
            a, w = traza(x, k)
            assert a == z
            previo = traza(x, k-1)[0] if k else 0
            ramas.append((x, k, w, previo))
        assert len(ramas) == len(set(ramas))
        n += len(ramas)
        for a, i, p, u in ramas:
            for b, j, q, v in ramas:
                if a > b or (i and j and u == v):
                    continue
                if 2**i*3**q <= 2**j*3**p:
                    continue
                assert any(x % 2 and x < 640 for x in (traza(a, k)[0] for k in range(i)))
                hallados.append((a, b, i, j, p, q, u, v, z))
    return sorted(hallados), n


def tabla():
    s = StringIO()
    w = csv.writer(s, lineterminator="\n")
    w.writerow(CABECERA.split(","))
    w.writerows(calcula()[0])
    return s.getvalue()


def muestra():
    filas, n = calcula()
    print(f"Todos los viajeros en W. Corte impar <640. Destinos {len(metas())}. "
          f"Entradas con fecha {n}.")
    print("Entradas sin cola común. Cada par de fechas se cuenta por separado.")
    for titulo, parte in [("Total", filas),
                          ("Distintos", [f for f in filas if f[0] < f[1]]),
                          ("Mismo viajero", [f for f in filas if f[0] == f[1]])]:
        pares = set(f[:2] for f in parte)
        V = Counter(2*f[-1] for f in parte)
        l = Counter(max(f[2:4]) for f in parte)
        print(titulo, len(parte), "contactos,", len(pares), "pares de orígenes.")
        print("  Por V clásica", sorted(V.items()))
        print("  Por máximo de fechas", sorted(l.items()))
        assert all(f[2] and f[3] and f[6] % 2 != f[7] % 2 for f in parte)
    print("Todos los contactos con V distinta de 4.")
    print(CABECERA)
    for f in filas:
        if f[-1] != 2:
            print(*f, sep=",")
    print("Par de ejemplo en la V 16, y primera traslación que conserva ambos padres.")
    for k in (0, 9):
        a, b = 8751+2**34*3**7*k, 8895+2**45*k
        assert (a % M, b % M) == (8751, 8895)
        z, p = traza(a, 34)
        assert p == 15 and traza(b, 45) == (z, 22)
        assert 3*traza(a, 33)[0]+1 == 2*z == traza(b, 44)[0]
        assert (a < b) == (k == 0)
        print(f"  k={k}. {a} y {b}. V={2*z}. T en 34 y 45. Clásico en 48 y 66.")


def contrasta():
    cpp = Path(__file__).with_name("CodexBContrasteInversiones.cpp")
    with tempfile.TemporaryDirectory() as d:
        exe = str(Path(d) / "literal")
        subprocess.run(["g++", "-std=c++17", "-O3", "-Wall", "-Wextra", "-Werror",
                        str(cpp), "-o", exe], check=True)
        r = subprocess.run([exe, str(R["FUENTE"])], check=True, capture_output=True)
    fuente = Path(__file__).resolve().parents[1] / "evidencia/CodexBInversiones45.csv"
    if fuente.read_bytes() != r.stdout:
        raise AssertionError("El árbol literal da otra tabla")
    print(r.stderr.decode("utf-8").strip())
    print("El árbol literal reproduce todas las filas del CSV en el mismo orden.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    o = p.add_mutually_exclusive_group()
    o.add_argument("--tabla", action="store_true")
    o.add_argument("--contraste", action="store_true")
    a = p.parse_args()
    if a.tabla:
        print(tabla(), end="")
    elif a.contraste:
        contrasta()
    else:
        muestra()
