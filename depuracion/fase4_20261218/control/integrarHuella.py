"""Contraste de la integración por marcas recorriendo las clases de t."""
from argparse import ArgumentParser
from array import array
from collections import defaultdict
from csv import reader
from fractions import Fraction
from pathlib import Path


def techo(x):
    return -(-x.numerator//x.denominator)


def main():
    parser = ArgumentParser(description=__doc__)
    for nombre in ("valores", "puntos", "resumen"):
        parser.add_argument("--"+nombre, type=Path, required=True)
    parser.add_argument("--tritos", type=int, required=True)
    parser.add_argument("--unidad", type=int, required=True)
    parser.add_argument("--pares", type=int, required=True)
    parser.add_argument("--tope", type=int, required=True)
    op = parser.parse_args()
    M = 3**op.tritos
    C = M//3
    E = op.pares
    marcas = defaultdict(list)
    resto = Fraction(1, 2**op.tope)
    with op.puntos.open(encoding="utf-8") as f:
        puntos = reader(f)
        next(puntos)
        for m, e, j in (map(int, fila) for fila in puntos):
            if e >= E:
                resto += Fraction(1, 4**e)
            else:
                assert j <= 16
                marcas[e].append(m)
    etiquetas = {}
    with op.valores.open(encoding="utf-8") as f:
        for e in reversed(range(E)):
            for p in (-1, 0):
                l, u = array("Q"), array("Q")
                for i in range(M):
                    a, b, c, d, h = map(int, next(f).split())
                    assert (a, b, c) == (e, p, i)
                    l.append(d)
                    u.append(h)
                etiquetas[e, p] = l, u
        assert next(f, None) is None
    cuenta = 0
    with op.resumen.open(encoding="utf-8") as f:
        tabla = reader(f)
        next(tabla)
        for origen in (65535, 262143, 327679, 458751, 524287):
            r, residuo, *publicado = map(int, next(tabla))
            assert origen == r and origen % 9 == residuo
            # Se usa el orden de t y se trabaja primero con una marca para
            # todos los parámetros. Cada límite se integra en la misma unidad.
            xs = [r+589824*t for t in range(C//9)]
            D = 9*4**E*op.unidad
            bajos, altos = [[[0]*len(xs) for _ in range(2)] for _ in range(2)]
            for e in sorted(marcas):
                factor = 4**(E-e)
                a, b = etiquetas[e, 0]
                c, d = etiquetas[e, -1]
                for m in marcas[e]:
                    for i, x in enumerate(xs):
                        z = (x+1) << e
                        h = (z-m) % M
                        j = (h+C) % M
                        k = (j+C) % M
                        v = (3*z-m) % M
                        bajos[0][i] = max(bajos[0][i], (a[h]+a[j]+a[k])*3*factor)
                        altos[0][i] += (b[h]+b[j]+b[k])*3*factor
                        bajos[1][i] = max(bajos[1][i], c[v]*factor)
                        altos[1][i] += d[v]*factor
                    if m == 1:
                        al_partir = sum(bajos[0]), sum(altos[0])
            t = [sum(bajos[0]), sum(min(D, v) for v in altos[0]),
                 sum(bajos[1]), sum(min(D, v) for v in altos[1])]
            union_min = union_max = diferencia_min = diferencia_max = 0
            for a, b, c, d in zip(bajos[0], altos[0], bajos[1], altos[1], strict=True):
                b, d = min(D, b), min(D, d)
                union_min += max(a, c)
                union_max += min(D, b+d)
                diferencia_min += max(b, c)-b
                diferencia_max += min(D, a+d)-a
            cuenta += 1
            total = len(xs)*D
            valores = [Fraction(v, total) for v in (*al_partir, *t, union_min, union_max)]
            valores += [(1-valores[3]+Fraction(diferencia_min, total))/2,
                        (1-valores[2]+Fraction(diferencia_max, total))/2]
            for i, factor in enumerate((0, 0, 0, 9, 0, 3, 0, 12, -9, Fraction(3, 2))):
                x = 10**9*max(0, min(1, valores[i]+factor*resto))
                y = techo(x) if i % 2 else int(x)
                assert y == publicado[i], (r, i, y, publicado[i])
        assert next(tabla, None) is None
    assert cuenta == 5


if __name__ == "__main__":
    main()
