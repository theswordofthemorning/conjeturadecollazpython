"""R84 y R85. Prueba frente a los 95 cortes y dos destinos fijos.

--padre R muestra la decisión para ese padre e identifica un obstáculo
si hacen falta dos impares después del paso 16. --tabla escribe el CSV.
"""
import argparse
from collections import Counter, defaultdict
import csv
from functools import cache
from pathlib import Path
import runpy
import sys

C = Path(__file__).resolve().parent
A = runpy.run_path(str(C/"CodexBRodeos.py"))
P = runpy.run_path(str(C/"CodexBPatrones.py"))
V = runpy.run_path(str(C/"CodexBRelevos.py"))
CLASES, posicion, vuelta = (A[n] for n in ("CLASES", "posicion", "vuelta"))
G, W, M, anterior = (V[n] for n in ("G", "W", "M", "anterior"))
MODELO = P["MODELO"]
assert set(MODELO) == W
U = (85378624703, 86406885497)
Z = (128067937055, 129610328246)
D = (7874257, 12822639)
PRUEBAS = tuple(zip(U, Z, D))
for u, z, d in PRUEBAS:
    assert 3*u+1 == 2*z and u % 2 and z % 3
    assert anterior(z) is None
    assert any(2*z % (3**h) == r for r, h in CLASES)
    assert any(pow(2, d, 3**h)*u % (3**h) == r for r, h in CLASES)
OBSTACULOS = tuple((A["elige"](r, h, 0), r, h) for r, h in CLASES)


@cache
def resultado(r):
    """Se cotejan tres decisiones equivalentes, empezando en los cortes."""
    g, p = G[r]
    h = p+2
    m, l = 3**h, vuelta(h)
    a = posicion(g, h)
    fallos = []
    for (b, d), s, k in OBSTACULOS:
        assert k > h
        if (2*g-s) % m and (a-b) % l >= d:
            fallos.append(s)
    falla = [z for u, z, d in PRUEBAS if (a-posicion(u, h)) % l >= d]
    i = (a-posicion(U[0], h)) % l
    corto = p <= 12 or p == 13 and i < D[0] or p == 14 and i < 3467545
    assert (not fallos) == (not falla) == corto
    assert pow(2, i, m)*U[0] % m == g
    return (p, g, i, 1 if corto else 2, falla[0] if falla else 0)


def tabla():
    for r in sorted(W):
        p, g, i, n, z = resultado(r)
        yield r, p, g, i, n, z, MODELO[r]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    g = ap.add_mutually_exclusive_group()
    g.add_argument("--tabla", action="store_true")
    g.add_argument("--padre", type=int)
    arg = ap.parse_args()
    if arg.padre is not None:
        r = arg.padre
        if r not in W:
            ap.error("El padre tiene que estar en la lista de 6800")
        p, g, i, n, z = resultado(r)
        print("Padre", r, "Modelo anterior", MODELO[r])
        print("Peso en 16", p, "Salida", g, "Índice desde el primer testigo", i)
        print("Mínimo de pasos impares adicionales para cubrir todo destino no múltiplo de tres", n)
        if z:
            print("Destino donde uno no basta", z)
        return
    if arg.tabla:
        w = csv.writer(sys.stdout, lineterminator="\n")
        w.writerow(("padre", "peso16", "salida16", "indice_t1", "impares", "falla_en", "modelo"))
        w.writerows(tabla())
        return
    a, b = defaultdict(Counter), defaultdict(Counter)
    reps = {}
    for r, p, _, _, n, z, s in tabla():
        a[p][n] += 1
        b[s][n] += 1
        reps.setdefault((s, n), r)
    print("Dos puntos de prueba", *Z)
    print("Contraste con los 95 cortes en los", len(W), "padres")
    print("Peso en 16, un impar, dos impares")
    for p in sorted(a):
        print(p, a[p][1], a[p][2])
    print("Total", *(sum(c[n] for c in a.values()) for n in [1, 2]))
    print("Modelos anteriores, modelos con la información extra", len(b), len(reps))
    print("Modelo que se divide, padres con uno, con dos, representante con uno, con dos")
    for s in sorted(b):
        if len(b[s]) == 2:
            print(s, b[s][1], b[s][2], reps[s, 1], reps[s, 2])
    print("Sólo con dos", sorted(s for s in b if not b[s][1]))
    for r in (27, 327679, 8935):
        print("Padre", r, "peso, salida, índice, mínimo, obstáculo si lo hay", resultado(r))


if __name__ == "__main__":
    main()
