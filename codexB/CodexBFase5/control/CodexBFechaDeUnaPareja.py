"""Codex B · R270–281. Primera repetición y fecha de ruptura.
Contrasta cuentas de texto, residuos de T y rectas de los 6800 padres.
La fecha es una posición inicial. La primera posición se llama cero.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import argparse
import runpy

R = runpy.run_path(str(Path(__file__).with_name("CodexBRelevos.py")))
M, W, T = (R[n] for n in ("M", "W", "T"))
assert __debug__ and M == 9 << 16


def v(d):
    assert d
    return (d & -d).bit_length()-1


def camino(x, n):
    y = [x]
    for _ in range(n):
        y.append(T(y[-1]))
    return y


def primera(y, k):
    a = {}
    for j in range(k+1):
        z = y[j] % (1 << k)
        if z in a:
            return a[z], j
        a[z] = j
    return None


def texto(s, k):
    # Sólo compara las palabras leídas de izquierda a derecha.
    vistos = set()
    for j in range(len(s)-k+1):
        vistos.add(s[j:j+k])
        if len(vistos) > k:
            return j
    return None


def rectangulo(s):
    # Cada rectángulo N+K usa un prefijo. R272, ambos sentidos.
    prefijos = [set() for _ in s]
    for n in range(len(s)):
        for k in range(1, len(s)-n+1):
            prefijos[k-1].add(s[n:n+k])
            c = len(prefijos[k-1])
            # Si hay <= t ventanas para algún t<=min(n,k), se
            # contrasta el menor t y también su vecino inferior.
            for t in range(max(1, min(c, k)-1), min(n, k, c)+1):
                l = n+k-t
                distintos = len({s[j:j+l] for j in range(t+1)})
                assert (c <= t) == (distintos <= t), (s, n, k, t)
                if c <= t:
                    assert len({s[j:j+n] for j in range(k+1)}) <= t


def contraste():
    cifras = 0
    for q, m in ((2, 13), (3, 8)):
        for s in product(range(q), repeat=m):
            cifras += 1
            rectangulo(s)
            for k in range(1, m//2+1):
                d = texto(s, k)
                if d is not None:
                    for u in range(k, min(d, len(s)-d)+1):
                        assert texto(s, u) == d
    print("Textos exhaustivos y sus prefijos (2^13 + 3^8)", cifras)


def fecha(y, k):
    # Se comprueban TODOS los pares con índice final a lo sumo k.
    if len(set(y[:k+1])) < k+1:
        return None
    return max(k, max(v(y[j]-y[i])+1 for j in range(1, k+1) for i in range(j)))


def caso(r, k):
    y = camino(r, 16)
    a = primera(y, k)
    if a is None:
        return k, None
    i, j = a
    n = 16-j
    b = y[j]-y[i]
    p = [sum(z % 2 for z in y[:l]) for l in (i, j)]
    g = 9*(3**p[1]-(3**p[0] << (j-i)))
    assert g % 2 and g*b > 0
    assert k <= v(b)
    # y_j-y_i = b + g*t*2^n, de signo fijo para todo t>=0.
    z = camino(r+M, 16)
    assert z[j]-z[i] == b+(g << n)
    if v(b) < n:
        return v(b)+1, None
    return 0, (i, j, n, g, b >> n)


def rama(info, d):
    i, j, n, g, h = info
    # v(g*t+h)=d  sii  g*t+h = 2^d mod 2^(d+1).
    mod = 2 << d
    a = (((1 << d)-h)*pow(g, -1, mod)) % mod
    return a, n+d+1


def prueba(r, k, t, d):
    y = camino(r+M*t, 2*d)
    a = primera(y, k)
    assert fecha(y, k) == d
    assert texto(bytes(z % 2 for z in y), k) == d
    assert primera(y, d) is None
    if a:
        i, j = a
        assert d == v(y[j]-y[i])+1
        assert all(primera(y, h) and texto(bytes(z % 2 for z in y), h) == d
                   for h in range(j, d))
    else:
        assert d == k


def arbol(k, tabla):
    c, u, signos = Counter(), Counter(), Counter()
    esperanza = Fraction()
    for r in sorted(W):
        d, a = caso(r, k)
        c[d] += 1
        if d:
            esperanza += d
            if not tabla:
                for t in (0, 1, 37):
                    prueba(r, k, t, d)
            continue
        i, j, n, g, h = a
        signos[g > 0] += 1
        u[j] += 1
        esperanza += n+2
        if tabla:
            print(r, i, j, n, g, h, sep=",")
            continue
        # Contraste con T para todas las primeras 64 ramas.
        vistos = set()
        for extra in range(6):
            b, w = rama(a, extra)
            for t in range(b, 64, 2 << extra):
                assert t not in vistos
                prueba(r, k, t, w)
                vistos.add(t)
        assert len(vistos) == 63
        t, = set(range(64))-vistos
        y = camino(r+M*t, j)
        assert v(y[j]-y[i]) >= n+6
        for extra in (16, 45, 100):
            b, w = rama(a, extra)
            prueba(r, k, b, w)
            prueba(r, k, b+(2 << extra), w)
    if tabla:
        return
    assert sum(c.values()) == len(W) and sum(u.values()) == c[0]
    print("k", k, "fijas para fechas k..15", *(c[d] for d in range(k, 16)))
    print("  variables", c[0], "por j=1..k", *(u[j] for j in range(1, k+1)),
          "positivas", signos[True], "negativas", signos[False])
    print("  media entre padres con índice uniforme por bits", esperanza/len(W),
          "cola para N>=15 multiplicada por 2^N",
          Fraction(sum(u[j] << (16-j) for j in u), len(W)))


def ultimo(x):
    # El límite es una protección del control para ejemplos concretos.
    y = camino(x, 1000)
    n = y.index(1)
    assert n > 0 and len(set(y[:n+1])) == n+1 and y[n-1] == y[n+1] == 2
    assert primera(y, n) is None and primera(y, n+1) == (n-1, n+1)
    return n


def principal():
    p = argparse.ArgumentParser()
    p.add_argument("--tabla", action="store_true")
    args = p.parse_args()
    if args.tabla:
        print("padre,i,j,n,g,h")
        arbol(8, True)
        return
    contraste()
    for k in range(1, 9):
        arbol(k, False)
    for x in (2, 3, 7, 27, 871, 65535, 327679):
        print("Primera llegada y último ancho limpio", x, ultimo(x))
    for r in (871, 65535, 327679):
        _, a = caso(r, 8)
        print("Padre", r, "i j n g h", *a)
        for e in (0, 1, 3, 8, 45):
            t, d = rama(a, e)
            print("  bits", e+1, "residuo", t, "fecha", d)


if __name__ == "__main__":
    principal()

