"""Comienzos de las 96 filas. Pruebas de INICIO_TERNARIO.md y FAMILIAS_EXPLICITAS.md."""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb
from pathlib import Path

from cotejar_tres_unos import caminar
from un_paso_mas import bloques


def camino(n, largo):
    """Recorrer por el paso clásico, juntando las dos operaciones tras un impar."""
    sitios = [n]
    for _ in range(largo):
        if n & 1:
            n = 3*n+1
        n >>= 1
        sitios.append(n)
    return sitios


def parametros(r, J):
    p, s = caminar(r, 5)
    g = 1+s
    q = 3**g
    assert 1 <= p <= q
    D = J-4
    N = D+g
    y0 = ((p+1)*3**D*pow(2, -D, 3**N)-1) % 3**N
    qs, x0 = bloques(y0, N)
    b = len(qs)+sum(qs)
    assert 3*(N-1) <= b <= 7*(N-1)
    assert caminar(x0, b) == (y0, N-1)
    assert x0 % 3 == y0 % 3 == 2
    h = 0
    while 3**(h+N-1) <= 2**(b+h):
        h += 1
    assert 1 <= h <= 10*(N-1)
    u = J-5+h
    I = 5+u+b
    assert I <= 18*J+17
    B = Fraction(3, 2)**(D-1)
    pendiente = Fraction(3, 2)**u * Fraction(3**(N-1), 2**b)
    assert B < pendiente < Fraction(3, 2)*B
    assert (Fraction(3, 2)*B-pendiente)*2**(u+b) >= 1
    return p, q, g, D, N, y0, x0, qs, b, u, I


def construir(r, J, L, clase=0):
    """Elegir el índice k en la clase ternaria pedida y fijar un tramo binario."""
    p, q, g, D, N, y0, x0, qs, b, u, I = parametros(r, J)
    assert 0 <= clase < 3**(J+1)
    c0 = (-(y0+1)*pow(3**N, -1, 2**L)) % 2**L
    x1 = x0 + 3*2**b*c0
    v2 = ((x1+1)*pow(3, -u, 2**(b+L))) % 2**(b+L)
    modulo = q*3**(J+1)
    v3 = ((p+1+q*clase)*pow(2, -u, modulo)) % modulo
    Q = 2**(b+L)*modulo
    v = Q+v2+2**(b+L)*((v3-v2)*pow(2, -b-L, modulo) % modulo)
    assert Q <= v < 2*Q
    P = 2**u*v-1
    k, resto = divmod(P-p, q)
    assert resto == 0 and k % 3**(J+1) == clase
    m = r+96*k
    H = m.bit_length()-1
    corte = I+(3**L).bit_length()-1
    assert I+L <= H <= I+L+2*J+6
    assert corte >= H+5
    sitios = camino(m, corte)
    assert sitios[5] == P
    x = sitios[5+u]
    assert x+1 == 3**u*v
    assert x >= x1 and (x-x1) % (3*2**(b+L)) == 0
    y = sitios[I]
    assert (y+1) % 2**L == 0 and y % 3**N == y0
    assert all(z >= 2*y for z in sitios[5+u:I])
    assert 2**(D-1)*(y+1) > 3**(D-1)*(P+1)
    assert 2**D*(y+1) < 3**D*(P+1)
    assert min(sitios[I:]) >= y
    w = 2**D*((y+1)//3**D)-1
    l, resto = divmod(w-p, q)
    assert resto == 0 and 0 <= l < k
    a = r+96*l
    assert caminar(a, 5)[0] == w and caminar(a, J+1)[0] == y
    assert 0 < a < m and (m-a) % 96 == 0
    return m, a, y, u, b, I, H, corte


def buscar(m, plazo, largo):
    """Primera reunión física, con cualquier menor de la fila y j≤plazo."""
    for i, y in enumerate(camino(m, largo)):
        actuales = [y]
        for j in range(plazo+1):
            if not actuales:
                break
            nuevos = []
            for z in actuales:
                if z < m and (m-z) % 96 == 0:
                    return i, j, z, y
                d = plazo-j
                if not d or 2**d*(z+1) > 3**d*m:
                    continue
                nuevos.append(2*z)
                if z % 3 == 2:
                    nuevos.append((2*z-1)//3)
            actuales = nuevos
    return None


def controlar(r, J, L, directo):
    m, a, y, u, b, I, H, corte = construir(r, J, L)
    if directo:
        assert buscar(m, J+1, I) == (I, J+1, a, y)
        assert buscar(m, J, corte-5) is None
    return u, b, I, H, corte-5


def cota(J, I, K, s):
    """Cota de la nota en la octava con K+1 cifras, sin logaritmos reales."""
    L = 4*J+24
    B = 2*J+6
    n = K-I-L-B
    assert n >= 1 and 3**s >= 2**n and s <= n
    cantidad = ((comb(n, s)+n-1)//n)*(2**B//3**(J+2))
    plazo = K+(3**s).bit_length()-1-n
    return cantidad, plazo


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--plazos", type=int, nargs="+", required=True)
    argumentos.add_argument("--directo", type=int, required=True)
    argumentos.add_argument("--tabla", type=int, required=True)
    opciones = argumentos.parse_args()
    if not __debug__ or min(opciones.plazos) < 5 or opciones.tabla not in opciones.plazos:
        raise ValueError("Se requieren aserciones, J≥5 y el plazo de la tabla")
    for J in opciones.plazos:
        L = 4*J+24
        filas = [controlar(r, J, L, J <= opciones.directo) for r in range(1, 97)]
        tiempos = Counter(f[2] for f in filas)
        print("J", J, "L", L, "filas", len(filas), "inversión física", J <= opciones.directo,
              "I mínimo, máximo y distintos", min(tiempos), max(tiempos), len(tiempos))
        if J == opciones.tabla:
            print("r u b I H sin_encuentro_hasta")
            for r, fila in enumerate(filas, 1):
                print(r, *fila)
    m, a, y, u, b, I, H, corte = construir(27, 64, 200)
    assert (u, b, I, H, corte) == (413, 308, 726, 1030, 1042)
    anterior = Path(__file__).with_name("evidencia_familia_726.txt").read_text(encoding="utf-8")
    assert f"m {m}\na {a}\ny {y}\n" in anterior
    print("Coincidencia de parámetros en 27 con J=64, L=200", u, b, I, H, corte)
    K = 2048
    n = K-I-(4*64+24)-(2*64+6)
    for s in (min(t for t in range(n+1) if 3**t >= 2**n), n):
        cuantos, plazo = cota(64, I, K, s)
        protegidos = (976*3**65+999)//1000
        print("K", K, "n", n, "s", s, "cota inferior", cuantos, "plazo excluido", plazo)
        print("Con la cota de la fila 27, exponente binario inferior",
              (protegidos*cuantos).bit_length()-1)


if __name__ == "__main__":
    ejecutar()
