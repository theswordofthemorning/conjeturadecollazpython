"""Leer sólo la segunda lista. Contrastar todos los padres para cada sitio alto."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from fractions import Fraction
from pathlib import Path


def datos(ruta):
    with ruta.open(encoding="utf-8") as archivo:
        for fila in DictReader(archivo):
            yield tuple(map(int, fila.values()))


def avanzados(L, z):
    x, w, suma = z, 0, 0
    for i in range(L):
        if x % 2:
            suma = 3*suma+(1 << i)
            x += 2*x+1
            w += 1
        x >>= 1
    assert (x << L) == z*3**w+suma
    return x, w


def comprobar(tabla, cola, lista, B):
    padres = list(datos(tabla))
    cortes = {r: d for r, d, _ in datos(cola)}
    recibidos = Counter()
    casos = []
    with lista.open(encoding="utf-8") as altas:
        for fila in altas:
            L, z = map(int, fila.split())
            x, w = avanzados(L, z)
            assert x > 2
            recibidos[L] += 1
            if w < B+11:
                continue
            for r, t, a, Y, W in padres:
                if cortes[r] <= L or w < W+B:
                    continue
                h = w-W-B
                M = (Y+1)*3**h-x
                if not 1 <= M <= (1 << h):
                    continue
                assert a == r+589824*t and a <= z
                # Llegada exacta a 1, con h pasos pares. En el conjunto
                # estudiado se contrasta también la alternativa M=1.
                u, pares, k = M, 0, 0
                while k < 4*h:
                    if u % 2:
                        u += 2*u-1
                    else:
                        pares += 1
                    u >>= 1
                    k += 1
                if u != 1 or pares != h:
                    k = -1
                else:
                    u, k = M, 0
                    while u > 1:
                        u = u//2 if not u % 2 else u+u//2
                        k += 1
                j, factor = 0, Fraction(2**(L-16), 3**B)
                while factor >= 1:
                    factor *= Fraction(2, 3)
                    j += 1
                assert j and 2**(L+j-1) > (a+65536*3**B)*3**(j-1)
                casos.append((r, L, z, h, x, M, k, j))
    return recibidos, sorted(casos)


def verificar_cotas(casos, colas, cotas, B, umbral):
    pagos = Counter()
    for r, L, *_ in casos:
        pagos[r] += 4**(650-L)
    valores = {}
    for r, corte, margen in datos(colas):
        n = pagos[r]*(65536*3**B)**2*10**15
        d = 4**650
        v = (n+d-1)//d
        assert 0 <= margen+v < umbral*10**15
        valores[r] = (corte, margen, v, margen+v)
    assert [(r, *valores[r]) for r in sorted(valores)] == list(datos(cotas))


def main():
    parser = ArgumentParser(description=__doc__)
    for nombre in ["tabla", "cola", "lista", "detalle", "resumen", "cotas"]:
        parser.add_argument("--"+nombre, type=Path, required=True)
    parser.add_argument("--reserva", type=int, required=True)
    parser.add_argument("--umbral", type=Fraction, required=True)
    op = parser.parse_args()
    altos, casos = comprobar(op.tabla, op.cola, op.lista, op.reserva)
    assert casos == list(datos(op.detalle))
    assert max(L for _, L, *_ in casos) <= 650
    verificar_cotas(casos, op.cola, op.cotas, op.reserva, op.umbral)
    cuentas = Counter(c[1] for c in casos)
    for L, _, _, n, _, m in datos(op.resumen):
        assert altos.pop(L, 0) == n and cuentas.pop(L, 0) == m
    assert not altos and not cuentas
    print(len(casos), "centros comprobados por orden de padre")


if __name__ == "__main__":
    main()
