"""Primer excesor físico y primer nombre aceptado por precio.
Para cada precio que cruza se contrasta el árbol entero con la poda.
Los enteros se recorren sólo hasta detectar el primer acierto.
"""
import argparse
import csv
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import runpy
import sys

PRECIOS = runpy.run_path(str(Path(__file__).with_name("CodexBPrecio.py")))
NIVELES = (1, 2, 3, 6, 7, 14, 15, 16, 23, 24, 25, 26, 64, 75, 76, 79, 80,
           81, 127, 128, 241, 242, 255, 256, 386, 394, 395, 512, 1024,
           2048, 4096, 4265, 4266, 4356, 4357, 4615, 4616, 6535, 6536,
           6559, 6560, 8192, 16384, 32768, 65535, 65536)


def cruce(x, n, precio):
    """La repetición cierra la búsqueda porque el ciclo multiplica por menos de 1."""
    j, z, num, den = 0, x, x, 1
    visto = {}
    while (num <= den * n if precio else z <= n):
        if z in visto:
            if num * visto[z][1] >= den * visto[z][0]:
                raise ArithmeticError("Producto del ciclo inesperado")
            return None
        visto[z] = num, den
        j += 1
        if z & 1:
            num *= 3
            z = 3*z+1
        z //= 2
        den *= 2
    if precio:
        assert j < z and n < z and 64*z**5 <= 12*(3*n)**6
        assert all(num*b > den*a for a, b in visto.values())
    return j, z, Fraction(num, den)


@lru_cache(None)
def etiquetas(p):
    """Recorre sin poda. Comprueba todos los sufijos antes de aceptar."""
    minimo = p
    mejor = (Fraction(1), p, 0)
    pila = [(p, 0, 1, True)]
    nodos = set()
    conservados = 0
    while pila:
        y, i, potencia, sigue = pila.pop()
        assert y not in nodos and 0 < y <= p
        nodos.add(y)
        if i:
            minimo = min(minimo, y)
            if sigue:
                conservados += 1
                mejor = min(mejor, (Fraction(1 << i, potencia), y, i))
        if 2*y < p:
            pila.append((2*y, i+1, potencia, sigue and 2**(i+1) < potencia))
        if y % 3 == 2:
            pila.append(((2*y-1)//3, i+1, 3*potencia,
                         sigue and 2**(i+1) < 3*potencia))
    assert mejor[1] >= minimo
    if (mejor, conservados) != PRECIOS["minimo"](p, (Fraction(1), p)):
        raise ArithmeticError(f"Discrepancia entre poda y árbol entero en {p}")
    return minimo, mejor[1], mejor[2]


def primero(n, precio):
    for x in range(1, n+1):
        t = cruce(x, n, precio)
        if t is None:
            continue
        j, p, q = t
        if not precio:
            assert etiquetas(p)[0] == x
            return x, j, p
        m, v, i = etiquetas(p)
        if v == x:
            assert i == j
            return v, j, p, q, m
    if n != 2:
        raise ArithmeticError(f"Lista vacía en {n}")
    return ("",)*(5 if precio else 3)


def principal():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--niveles", nargs="+", type=int, default=NIVELES)
    a = ap.parse_args()
    if not __debug__ or min(a.niveles) <= 0:
        raise ValueError("Se requieren niveles positivos y comprobaciones habilitadas")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["N", "menor_exceso", "fecha_T", "sitio_T", "V_N", "fecha_precio",
                  "sitio_precio", "pendiente_por_V_N", "socio"])
    ultimo = 0, 0, 0
    for n in sorted(set(a.niveles)):
        real = primero(n, False)
        valor = primero(n, True)
        if n != 2:
            v, _, p, _, m = valor
            assert real[0] <= m <= v
            assert v > ultimo[0] or (v == ultimo[0] and m <= ultimo[1] and p >= ultimo[2])
            ultimo = v, m, p
        out.writerow([n, *real, *valor])


if __name__ == "__main__":
    principal()
