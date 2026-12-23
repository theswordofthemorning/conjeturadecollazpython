"""Regla de las dos cimas con cocientes exactos.
Lee el árbol desde la cima. El archivo Lean independiente demuestra
el algoritmo. Este control no consulta copias de enteros grandes.
"""

import argparse
import csv
from fractions import Fraction
from pathlib import Path
import runpy
import sys


def atajo(x):
    return (3*x + 1 if x % 2 else x) // 2


def cima(x):
    while x % 2:
        x = atajo(x)
    return x


def minimo(raiz, umbral):
    """Orden (precio inverso de llegada, entero). Se excluye la raíz."""
    mejor = None
    n = 0
    pila = [(Fraction(1), raiz, 0)]
    while pila:
        precio, y, j = pila.pop()
        pre = [(2*precio, 2*y)]
        if y % 3 == 2:
            pre.append((2*precio/3, (2*y-1)//3))
        for s, z in pre:
            if (s, z) >= umbral:
                continue
            # Cada entrada aceptada marca récord al llegar a la raíz.
            assert 0 < s < 1 and 0 < z < raiz and atajo(z) == y
            n += 1
            rama = (s, z, j+1)
            if mejor is None or rama < mejor:
                mejor = rama
            pila.append(rama)
    assert mejor is not None
    return mejor, n


def retirado(p):
    if p <= 0 or p % 6 != 2:
        raise ValueError("Se requiere una cima par de resto 2 módulo 6")
    (ra, a, i), na = minimo(p, (Fraction(1), p))
    u, factor = p, Fraction(1)
    for k in range(2*p*p + 1):
        if factor < ra:
            return a, (na, a, i, ra, k, u, factor, "baja", "", "", "", "")
        if factor > 1:
            (rb, b, j), nb = minimo(u, (1/factor, p))
            perdedor = max((ra / factor, a), (rb, b))[1]
            return perdedor, (na, a, i, ra, k, u, factor, "sube", nb, b, j, rb)
        factor *= Fraction(3 if u % 2 else 1, 2)
        u = atajo(u)
    return a, (na, a, i, ra, k, "", "", "sin récord", "", "", "", "")


def siguiente(x):
    if x < 0:
        raise ValueError("Use un natural")
    if x % 6 not in (1, 3):
        return x
    return retirado(cima(x))[0]


def contrasta(tope):
    control = runpy.run_path(str(Path(__file__).with_name("CodexBTechos.py")))
    gastos, _, _ = control["por_componentes"](tope)
    assert set(gastos.values()) == set(range(2, tope+1, 6))
    for x, p in gastos.items():
        otra = retirado(p)[0]
        if otra != x:
            raise ArithmeticError(f"Cima {p}, retirado físico {x}, por precio {otra}")
    print("Coincidencias verificadas entre L y L* hasta la cima", tope, "=", len(gastos),
          file=sys.stderr)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--nombres", nargs="+", type=int,
                   default=[1, 3, 7, 9, 13, 27, 31, 91, 103, 175, 111, 283, 319, 159, 607])
    p.add_argument("--comparar", type=int, default=0)
    a = p.parse_args()
    if not __debug__:
        raise ValueError("Las comprobaciones deben estar habilitadas")
    if a.comparar > 0:
        contrasta(a.comparar)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["x", "P", "n_izq", "a", "i", "precio_a_en_P", "k", "sitio",
                  "pendiente_desde_P", "decision", "n_der", "b", "j", "precio_b_en_sitio", "L_estrella"])
    for x in a.nombres:
        if x <= 0 or x % 6 not in (1, 3):
            raise ValueError(f"{x} fuera del conjunto admisible")
        h = cima(x)
        z, detalle = retirado(h)
        out.writerow([x, h, *detalle, z])


if __name__ == "__main__":
    principal()
