"""Progresiones que sobrepasan por primera vez el coste sólo con impares."""
from argparse import ArgumentParser
from csv import reader
from pathlib import Path


def filas(fichero):
    with fichero.open(encoding="utf-8") as f:
        datos = reader(f)
        next(datos)
        for fila in datos:
            yield tuple(map(int, fila))


def camino(x, n):
    salida = [x]
    for _ in range(n):
        x = (3*x+1)//2 if x % 2 else x//2
        salida.append(x)
    return salida


def cruzar(x, y):
    for j, (origen, visita) in enumerate(zip(x, y)):
        if origen == visita:
            return j
    raise AssertionError((x, y))


def validar(a, B, L, z, t):
    P = 3**t
    v = -(z+1)*pow(2, -L, P) % P
    assert v and 2**t*(z+1) < P*a
    assert 2**(L+t) < 2**16*3**(B+t)
    assert 2**(L+t-1) > 3**(t-1)*(a+65536*3**B)
    assert 2**(L+t) > 3**(t-1)*(a+65536*3**B)+P
    d = L+t-16
    n = camino(a, 16)
    s = camino(z, L)
    assert n[-1] == s[-1]
    assert sum(u % 2 for u in s[:-1])-sum(x % 2 for x in n[:-1]) == B
    j = cruzar(n, s[L-16:])
    for q in (0, 1, 2):
        p = v+P*q
        x = a+(3**B*p << 16)
        u, resto = divmod(z+(p << L)+1, P)
        y = (u << t)-1
        assert not resto and 0 < y < x
        a1 = camino(x, 16)
        a2 = camino(y, L+t)
        assert a2[t] == z+(p << L)
        assert cruzar(a1, a2[d:]) == j
    return d, j, v, P


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--tabla", type=Path, required=True)
    parser.add_argument("--centros", type=Path, required=True)
    parser.add_argument("--reserva", type=int, required=True)
    op = parser.parse_args()
    tabla = {r: a for r, _, a, _, _ in filas(op.tabla)}
    print("padre,L,z,t,diferencia,primer_j_pareja,v,modulo")
    for r, L, z, h, sitio, M, k, t in filas(op.centros):
        assert M == 1
        if h:
            assert k == -1
            continue
        assert k == 0 and camino(z, L)[-1] == sitio
        print(r, L, z, t, *validar(tabla[r], op.reserva, L, z, t), sep=",")


if __name__ == "__main__":
    main()
