"""Certificado finito del comienzo y construcción de FAMILIA_726.md."""

import argparse
from fractions import Fraction

from cotejar_tres_unos import caminar, paso
from un_paso_mas import bloques


MODULO = 3**70 * 2**80
P0 = 71 + 3**70 * ((-72*pow(3**70, -1, 2**80)) % 2**80)


def fisico(v):
    """Todas las rutas de inversión que todavía pueden llegar a un menor."""
    nodos = 0

    def buscar(z, quedan):
        nonlocal nodos
        nodos += 1
        if (z+1)*2**quedan >= (P0+1)*3**quedan:
            return
        assert z >= P0 or z % 243 != 71
        if quedan and z % 3:
            buscar(2*z, quedan-1)
            if z % 3 == 2:
                buscar((2*z-1)//3, quedan-1)

    y = caminar(P0, v)[0]
    if v == 0:
        buscar(y, 65)
    else:
        buscar(2*y, 59)
    return nodos


def por_numeradores(v):
    """Inversión alternativa por niveles. z=(2^d*y-B)/3^s."""
    y = ((P0+1) >> v)*3**v-1
    limite = 60 if v else 65
    nivel = [(0, 0)]
    nodos = 0
    for d in range(limite+1):
        siguiente = []
        for s, B in nivel:
            nodos += 1
            num, den = (y << d)-B, 3**s
            assert num > 0 and num % den == 0
            if num < den*P0:
                assert (num-71*den) % (243*den) != 0
            # El mejor cociente de un camino completado se logra con todo impar.
            # El aditivo máximo de una palabra de largo D es 3^D−2^D.
            D = limite
            if (y << D) >= 3**(s+D-d)*P0 + 3**D-2**D:
                continue
            if d == D:
                continue
            siguiente.append((s, 2*B))
            if (d or not v) and (2*num-den) % (3*den) == 0:
                siguiente.append((s+1, 2*B+den))
        nivel = siguiente
    return nodos


def certificado():
    assert 0 < P0 < MODULO and P0 % 3**70 == 71 and (P0+1) % 2**80 == 0
    assert P0 > 3**65
    print("P0", P0)
    print("Nodos físicos", sum(fisico(v) for v in range(60)))
    print("Nodos por numeradores", sum(por_numeradores(v) for v in range(60)))


def camino(n, largo):
    sitios = [n]
    for _ in range(largo):
        sitios.append(paso(sitios[-1]))
    return sitios


def construir(L):
    y0 = (72*3**60*pow(2, -60, 3**65)-1) % 3**65
    qs, x0 = bloques(y0, 65)
    b = sum(qs)+len(qs)
    assert b == 308 and x0 % 3 == 2
    assert caminar(x0, b) == (y0, 64)
    B = Fraction(3, 2)**59
    pendiente = Fraction(3, 2)**413 * Fraction(3**64, 2**b)
    assert B < pendiente < Fraction(3, 2)*B-1
    c = (-(y0+1)*pow(3**65, -1, 2**L)) % 2**L
    x1 = x0 + 3*2**b*c
    v2 = ((x1+1)*pow(3**413, -1, 2**(b+L))) % 2**(b+L)
    v3 = (72*pow(2, -413, 3**70)) % 3**70
    base = 2**(b+L)*3**70
    v = base + v2 + 2**(b+L)*((v3-v2)*pow(2, -b-L, 3**70) % 3**70)
    P = 2**413*v-1
    assert base <= v < 2*base and P % MODULO == P0
    m = 27+96*((P-71)//243)
    h = m.bit_length()-1
    corte = 726+(3**L).bit_length()-1
    assert corte >= h
    sitios = camino(m, corte)
    x, y = sitios[418], sitios[726]
    assert sitios[5] == P and (x-x1) % (3*2**(b+L)) == 0 and x >= x1
    assert x+1 == 3**413*v
    assert (y+1) % 2**L == 0 and y % 3**65 == y0
    assert all(z >= 2*y for z in sitios[418:726])
    assert 726+L <= h <= 726+L+111
    assert all(z+1 > B*(P+1) for z in sitios[726:])
    w = 2**60*((y+1)//3**60)-1
    assert w % 243 == 71 and 0 < w < P
    a = 27+96*((w-71)//243)
    assert 27 <= a < m and a % 96 == m % 96 == 27
    assert caminar(a, 5)[0] == w and caminar(a, 65)[0] == y
    print("L", L, "h", h, "sin_j_hasta_64_inclusive", corte, "i", 726, "j", 65)
    print("m", m)
    print("a", a)
    print("y", y)


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--longitudes", nargs="+", type=int, required=True)
    opciones = argumentos.parse_args()
    if not __debug__ or min(opciones.longitudes) < 200:
        raise ValueError("Se requieren aserciones y L≥200")
    assert 3**200 >= 2**311 and 3**70 < 2**111
    certificado()
    for L in opciones.longitudes:
        construir(L)


if __name__ == "__main__":
    ejecutar()
