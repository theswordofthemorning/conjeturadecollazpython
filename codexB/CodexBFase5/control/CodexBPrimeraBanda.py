"""Codex B · R102. Primera entrada en la banda [1,2) y regla de la mitad.

--padre R --indice T --corte J lee un viajero de W. La primera entrada
se busca desde J hasta J+floor(log2 Y). --entero Y admite cualquier Y>0.
--plazo N imprime el recuento de prefijos por peso a 16. Sin parámetros
se contrastan las cuentas finitas y los certificados de ejemplo.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import runpy
import sys

BASE = Path(__file__).resolve().parents[1]
R = runpy.run_path(str(BASE/"control"/"CodexBVeintisiete.py"))
T, G, W, M, P = (R[k] for k in ("T", "G", "W", "M", "P"))


def palabra(x, j):
    bits = []
    for _ in range(j):
        bits.append(x % 2)
        x = T(x)
    return tuple(bits)


def evalua(y, j=16, mostrar=False):
    if y < 1 or j < 0:
        raise ValueError("Se necesita un entero positivo y un corte no negativo")
    z, p = y, 1
    for i in range(j):
        p *= 3 if z % 2 else 1
        z = T(z)
        if p <= 2**(i+1):
            if mostrar:
                print("Pendiente no alta en", i+1)
            return None
    d = j
    while p >= 2**(d+1):
        if 2**(d+1-j) > y:
            if mostrar:
                print("Entrada fuera del plazo")
            return None
        p *= 3 if z % 2 else 1
        z = T(z)
        d += 1
    assert 2**d <= p < 2**(d+1) and (d == 0 or z > y)
    a = ((z+1) & -(z+1)).bit_length()-1
    cima = 3**a*((z+1) >> a)-1
    if mostrar:
        print("Origen", y, "corte", j, "entrada", d, "valor", z, "racha", a)
    if z >= 2*y or a < 4 or cima % 4:
        if mostrar:
            print("Sin descarte por esta regla")
        return None
    m = z//2
    x = y
    assert 0 < m < y
    for _ in range(d+a+2):
        x = T(x)
        assert x > y
    u = m
    for _ in range(a+1):
        u = T(u)
    assert x == u == cima//4
    if mostrar:
        print(f"T^{d+a+2}({y}) = T^{a+1}({m}) = {u}")
    return d, a, m, u


@lru_cache(None)
def entran(p, q, n):
    """Número de palabras de n bits que entran. No cuentan los bits posteriores."""
    libres = Counter({p: 1})
    for _ in range(n):
        prox = Counter()
        for a, c in libres.items():
            if a >= 2*q:
                prox[a] += c
                prox[3*a] += c
        libres = prox
        q *= 2
    siguen = sum(c for a, c in libres.items() if a >= 2*q)
    return 2**n-siguen


def tabla(n):
    print("Plazo adicional", n)
    for p in range(11, 17):
        a = entran(3**p, 65536, n)
        assert 2*65536*4**n*(2**n-a)**2 <= 3**p*15**n
        print("Peso", p, "entran", a, "de", 2**n, "proporción", Q(a, 2**n))


def lee(x, p, q, n, m):
    """La decisión parcial análoga a los dos certificados en Lean."""
    for i in range(n+1):
        if p < 2*q:
            a = ((x+1) & -(x+1)).bit_length()-1
            if a < 4:
                return -1
            if a >= 4+m:
                return 0
            return 1 if (3**a*((x+1) >> a)-1) % 4 == 0 else -1
        p *= 3 if x % 2 else 1
        q *= 2
        x = T(x)
    return 0


def contrastes():
    total = 0
    for j, w in ((0, 0), (5, 4), (16, 11), (16, 12), (16, 13), (16, 16)):
        p, q = 3**w, 2**j
        for n, m in ((0, 1), (1, 0), (4, 3), (7, 2), (10, 1)):
            corte = 2**(n+m+5)
            a = entran(p, q, n)
            for z, d in ((0, 1), (37, 3**(w+5))):
                c = Counter(lee(z+d*i, p, q, n, m) for i in range(corte))
                assert c[1] == (2**m-1)*a and c[-1] == (2**(m+5)-2**m-1)*a
                total += corte
    print("Lecturas binarias contrastadas", total)
    for r in W:
        g, p = G[r]
        assert p == sum(palabra(r, 16))
        assert all(3**sum(palabra(r, i)) > 2**i for i in range(1, 17))
        assert 3**p >= 2**17
    print("Padres de arranque contrastados", len(W))


def main():
    if not __debug__:
        raise ValueError("Activar las aserciones")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--padre", type=int)
    p.add_argument("--indice", type=int, default=0)
    p.add_argument("--entero", type=int)
    p.add_argument("--corte", type=int, default=16)
    p.add_argument("--plazo", type=int)
    a = p.parse_args()
    if a.corte < 0 or a.indice < 0 or (a.plazo is not None and a.plazo < 0):
        p.error("Índices y plazos no negativos")
    if a.plazo is not None:
        tabla(a.plazo)
    elif a.padre is not None or a.entero is not None:
        if a.padre is not None and (a.entero is not None or a.padre not in W):
            p.error("Usar sólo --entero Y o un padre de W con --indice T")
        y = a.entero if a.entero is not None else P(a.padre, a.indice)
        if y < 1:
            p.error("Y debe ser positivo")
        evalua(y, a.corte, True)
    else:
        contrastes()
        for n in (16, 64, 128):
            tabla(n)
        for r in (27, 91, 111, 639, 327679):
            t = next(t for t in range(100000) if evalua(P(r, t)))
            print("Primer ejemplo", r, "índice", t)
            evalua(P(r, t), mostrar=True)


if __name__ == "__main__":
    if hasattr(sys, "set_int_max_str_digits"):
        sys.set_int_max_str_digits(0)
    main()
