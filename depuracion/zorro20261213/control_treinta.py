"""Costo exacto de las treinta clases de primer intercambio hasta doce pasos."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import re

from control_marcas import RAZON, fallo, marca, unidad, valoracion, vuelta


PESOS = 13, 21, 43


def clases(hasta):
    filas = []
    for l in range(1, hasta+1):
        for r in range(0, 1 << l, 4):
            salida = vuelta(r, l)
            if salida is None or salida[:2] != (l, True):
                continue
            _, _, p, v = salida
            x = next(n for n in range(r, 3 << l, 1 << l) if n % 3 == 2)
            y = v+3**p*(x >> l)
            k, _ = unidad(y)
            assert k in (1, 2) and marca(y) is not None
            assert (v+1)*(1 << l) > (r+1)*3**p
            assert all(r % (1 << h) != a for h, a, *_ in filas)
            filas.append((l, r, v, 3**p, 4-k, marca(y), p))
    texto = Path(__file__).with_name('Treinta.lean').read_text(encoding='utf-8')
    tabla = texto.split('def datos : List Dato := [')[1].split(']')[0]
    lean = [tuple(map(int, t)) for t in re.findall(r'\((\d+),(\d+),(\d+),(\d+)\)', tabla)]
    assert lean == [(l, r, v, p-1) for l, r, v, _, _, _, p in filas]
    assert len(lean) == 30
    return filas


def umbral(fila, razon):
    l, _, _, b, _, _, _ = fila
    cota = Fraction(b, 1 << l)*razon
    h = 0
    while cota >= 1:
        cota /= RAZON
        h -= 1
    while cota*RAZON < 1:
        cota *= RAZON
        h += 1
    return h


def coste(filas, i, j, razon):
    # Cota inferior, exacta si todos los umbrales son al menos m.
    v = Fraction(0)
    for fila in filas:
        l, _, _, _, m, destino, _ = fila
        if destino == j:
            v += fallo(m, max(m, umbral(fila, razon)))/(1 << (l-2))
    return v*(27 if i == 0 else 1)


def cortes(filas, i, j):
    # r=c_j/c_i. En los extremos r≤1 y r≥6 basta una sola dirección.
    extremos = coste(filas, j, i, Fraction(1)), coste(filas, i, j, Fraction(6))
    puntos = {Fraction(1), Fraction(6)}
    for fila in filas:
        l, _, _, b, m, destino, _ = fila
        if destino not in (i, j):
            continue
        d = m+1
        z = Fraction(b, 1 << l)*RAZON**d
        while z <= 6:
            r = z if destino == i else 1/z
            if 1 < r < 6:
                puntos.add(r)
            z *= RAZON
            d += 1

    def suma(r):
        return coste(filas, i, j, r)+coste(filas, j, i, 1/r)

    trozos = []
    puntos = sorted(puntos)
    for a, b in zip(puntos, puntos[1:]):
        precio = suma((a+b)/2)
        assert min(suma(a), suma(b)) >= precio
        trozos.append((precio, a, b))
    trozos.sort()
    assert min(extremos) > trozos[1][0] > trozos[0][0]
    print("Par, intervalos y extremos", i, j, len(trozos), *extremos)
    for v, a, b in trozos[:2]:
        print("Coste y extremos abiertos", v, a, b)
    return trozos


def minimo(filas):
    mn, mo, no = (cortes(filas, i, j) for i, j in ((0, 1), (0, 2), (1, 2)))
    assert mo[0][1] > mn[0][2]*no[0][2]
    assert no[1][0]-no[0][0] < min(mn[1][0]-mn[0][0], mo[1][0]-mo[0][0])
    assert no[2][0] > no[1][0]
    assert [r[1:] for r in (mn[0], mo[0], no[1])] == [
        (Fraction(6561, 4096), Fraction(32768, 19683)),
        (Fraction(1594323, 524288), Fraction(65536, 19683)),
        (Fraction(531441, 262144), Fraction(131072, 59049))]
    for i, j, (v, a, b) in ((0, 1, mn[0]), (0, 2, mo[0]), (1, 2, no[1])):
        assert a < Fraction(PESOS[j], PESOS[i]) < b
        for l, _, _, factor, m, destino, _ in filas:
            if destino in (i, j):
                mayor = b if destino == j else 1/a
                assert mayor*RAZON**m*factor <= 1 << l
        for r in (a, b):
            assert coste(filas, i, j, r)+coste(filas, j, i, 1/r) > v
    diagonal = sum(coste(filas, i, i, Fraction(1)) for i in range(3))
    return diagonal+mn[0][0]+mo[0][0]+no[1][0]


def verificar(filas):
    fuera = 1-sum(Fraction(1, 1 << (l-2)) for l, *_ in filas)
    assert fuera == Fraction(845, 1024)
    optimo = fuera+minimo(filas)/108
    inferiores = 0
    for fila in filas:
        l, r, v, b, m, j, _ = fila
        extra = (v+1)*(1 << l)-b*(r+1)
        tabla = []
        for i, a in enumerate(PESOS):
            razon = Fraction(PESOS[j], a)
            h = umbral(fila, razon)
            assert h >= m
            tabla.append(h)
            # Los únicos x que podrían fallar aun con d≤h están acotados.
            tope = int(extra/((1 << l)/(RAZON**h*razon)-b))
            for x in range(r, tope, 1 << l):
                if x % 3 != 2 or marca(x) != i:
                    continue
                y = v+b*(x >> l)
                d = max(0, unidad(x)[0]-4)+min(m, valoracion(y+1, 2))
                assert d > h or RAZON**d*razon*(y+1) < x+1
                inferiores += 1
        print("Fila, resto, marca de salida y tres umbrales", l, r, 'MNO'[j], *tabla)
    for pesos in ((1, 1, 1), PESOS):
        total = fuera+sum(coste(filas, i, j, Fraction(pesos[j], pesos[i]))
                          for i in range(3) for j in range(3))/108
        print("Pesos y densidad en S", pesos, total)
    print("Casos físicos bajo las cotas de excepción", inferiores)
    assert total == optimo == Fraction(106072784359937, 128536820158464)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, choices=[12], required=True)
    verificar(clases(parser.parse_args().hasta))
