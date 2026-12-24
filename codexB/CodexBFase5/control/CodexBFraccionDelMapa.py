"""Codex B · R397–430. Pruebas aritméticas distintas de la formalización.
T cuenta un paso para cada impar seguido de su primera división por dos.
Todos los cálculos son con enteros o fracciones exactas.
"""
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path
import runpy

F = runpy.run_path(str(Path(__file__).with_name("CodexBFechaDeUnaPareja.py")))
M, W, T, v, camino = (F[k] for k in ("M", "W", "T", "v", "camino"))
assert __debug__ and len(W) == 6800


def tinta(x, n):
    f = 0
    for j in range(n):
        f = 3*f + ((x & 1) << (3*j))
        x = T(x)
    assert 0 <= 5*f <= 8**n-3**n
    return f


def mapa(x, n):
    return -tinta(x, n)*pow(3, -n, 8**n) % 8**n


def firmado(x, m):
    return (x+m//2) % m-m//2


def fraccion(x):
    ruta = [x]
    while ruta[-1] > 2:
        assert len(ruta) < 2000
        ruta.append(T(ruta[-1]))
    d = len(ruta)-1
    p = 3 if ruta[-1] == 1 else 8
    q = 55
    for z in reversed(ruta[:-1]):
        p, q = 8*p-(z & 1)*q, 3*q
    assert q == 55*3**d and gcd(p, q) == 1
    assert p == 8**d*(3 if ruta[-1] == 1 else 8)-55*tinta(x, d)
    assert 3*8**d <= p <= 8*8**d
    if d:
        assert ruta[-2:] == [4, 2]
        assert 31*8**(d-1)+33*3**(d-1) <= p
    m = len(ruta)*2+22
    w = mapa(x, m)
    assert (q*w-p) % 8**m == 0
    # Reconstrucción literal de los bloques 100 y 010 tras desplazar 1/5.
    y = (w+pow(5, -1, 8**m)) % 8**m
    for a in camino(x, m)[:-1]:
        assert y % 8 == (2 if a & 1 else 5)
        y = T(T(T(y)))
    # Una comparación en el mismo mapa distingue todas las cotas de d.
    c = (55*w) % 8**m
    assert 3**(d+4)*(x+1) < 2**m
    for b in range(d+2):
        assert (c <= 8**(b+1)) == (d <= b)
        if d <= b:
            assert c == 3**(b-d)*p
        c = 3*c % 8**m
    return ruta, Fraction(p, q)


def pareja(u, w):
    if len(u[0]) < len(w[0]):
        u, w = w, u
    r, p = u
    s, q = w
    x, y = r[0], s[0]
    assert x != y and v((p-q).numerator) == 3*v(x-y)
    a = len(r)-len(s)
    assert r[-1] == s[-1] == 2
    d = next(i for i, t in enumerate(s) if r[a+i] == t)
    z = 3**a*p-8**a*q
    assert z.denominator == 3**d
    assert z.numerator == 8**a*tinta(y, d)-tinta(x, a+d)
    # R423. Las dos lecturas se calculan una sola vez para todo el horizonte.
    H = len(r)-1
    N = (3**H*(max(x,y)+1)).bit_length()
    A, B = mapa(x, N), mapa(y, N)
    modulo = 8**N
    for lag in {0, a, a+1}:
        g = (3**lag * A-8**lag * B) % modulo
        for j in range(1+min(H-lag, len(s)-1)):
            m = lag+j
            c = firmado(g, modulo)
            if r[m] == s[j]:
                assert 5*abs(c) < 8**m
                assert (j == 0 or c % 3 != 0) == (j == 0 or r[m-1] != s[j-1])
            else:
                assert 5*abs(c) > 4*8**m
            g = 3*g % modulo
    return d, len(s)-1-d


def borde(m, k):
    assert (2**k+2) % 3**m == 0
    x = 2**m*((2**k+2)//3**m)-1
    assert 3**m*(x+1) == 2**m*(2**k+2)
    y = 1 if m % 2 == 0 else 2
    assert camino(x, m)[m] == 2**k+1 and camino(y,m)[m] == 1
    for n in [m+k, m+k+1]:
        a = firmado(3**m*(mapa(x,n)-mapa(y,n)), 8**n)
        assert (5*abs(a) < 8**m) == (n == m+k)
        if n == m+k:
            assert a % 3 and a == tinta(y,m)-tinta(x,m)
        else:
            assert 5*abs(a) > 4*8**m
    return x, y


if __name__ == "__main__":
    for x in [1, 2, 3, 4, 5, 27, 327679]:
        r, p = fraccion(x)
        print("x", x, "d", len(r)-1, "P/Q", p)
    padres = sorted(W)
    datos = [fraccion(x) for x in padres]
    fechas = [len(t[0])-1 for t in datos]
    print("representantes_t0", len(padres), "fechas_distintas", len(set(fechas)))
    for j in [min(fechas), max(fechas)]:
        xs = [r[0] for r,_ in datos if len(r)-1 == j]
        print("d", j, "cantidad", len(xs), "menor", min(xs))
    adelantos = Counter()
    for i, t in enumerate(datos):
        d, antes = pareja(t, datos[(i+1)%len(datos)])
        adelantos[antes] += 1
    print("pares_consecutivos_ciclicos", adelantos.total(), "antes_del_dos", adelantos.total()-adelantos[0])
    print("mayor_adelanto", max(adelantos))
    for m in range(1,9):
        k = 1+3**(m-1)
        x, y = borde(m, k)
        print("borde", "m", m, "k", k, "bits_x", x.bit_length(), "y", y)
    # Valores de la cabecera del padre 327679 para situar el umbral.
    r = 327679
    z = camino(r, 16)
    s = sum(i & 1 for i in z[:-1])
    print("cabecera", r, "peso", s, "destino", z[-1])
    print("OK")
