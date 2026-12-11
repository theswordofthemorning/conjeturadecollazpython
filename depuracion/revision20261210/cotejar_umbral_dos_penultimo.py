"""Compara el umbral de ganancia dos con la ausencia de visita antes del descenso."""
import argparse
from fractions import Fraction

from cotejar_lista_antepasadas import minima_por_intervalo
from cotejar_maximo_inverso import arbol_entero
from cotejar_penultimo_y_ganancia import paso, primeros_origenes


def verificar_separaciones(tope):
    separacion = Fraction(1)
    pendientes = []
    for s in range(1, tope + 1):
        tres = 3 ** s
        dos = 1 << (tres.bit_length() - 1)
        separacion = min(separacion, Fraction(tres - dos, dos), Fraction(2 * dos - tres, tres))
        if s <= 6:
            assert 3 * 128 * separacion > 2 * s * (1 + separacion)
        if 3 * (1 << s) * separacion <= 2 * s * (1 + separacion):
            pendientes.append(s)
    assert pendientes == list(range(1, 7))
    assert 2**512 > (4 * 512)**16
    return pendientes


def censar_llegadas(limite):
    """Primeras llegadas por encima del origen y con el presupuesto propio del blanco."""
    minimas, ganadoras, maximos = {}, {}, {}
    for n in range(1, limite + 1):
        z, h, r = n, 0, 0
        vistos = set()
        while z >= n and z not in vistos:
            vistos.add(z)
            if z <= limite and r < z.bit_length():
                minimas.setdefault(z, n)
                g = Fraction(3 ** r, 1 << h)
                if z not in maximos or g > maximos[z]:
                    maximos[z] = g
                    ganadoras[z] = n
            r += z % 2
            h += 1
            z = paso(z)
    return minimas, ganadoras, maximos


def verificar_bordes():
    excepciones = []
    for y in range(2, 128, 2):
        for s in range(y.bit_length()):
            palabras = arbol_entero(y, s, Fraction(1))
            opciones = [(Fraction(3 ** r, 1 << h), ((y << h) - aditivo) // 3 ** r)
                        for h, r, aditivo in palabras]
            g = max(ganancia for ganancia, n in opciones)
            b = min(n for ganancia, n in opciones if ganancia == g)
            a, _ = minima_por_intervalo(y, s)
            if (g < 2) != (2 * a > y):
                excepciones.append((y, s))
            if g < 2:
                assert a == b
    assert excepciones == [(2, 1)]
    print('Bordes pares hasta 126, todos los presupuestos hasta el de bits: excepción (y,s)=(2,1).')


def originales(hasta):
    minimas = primeros_origenes(hasta, False)
    sin_visita, censuradas = set(), set()
    infinitas_por_ciclo = set()
    for m in range(2, hasta + 1):
        x, r = m, 0
        vistos = set()
        while x >= m and x not in vistos:
            vistos.add(x)
            y = x
            r += x % 2
            x = paso(x)
        if x >= m:
            infinitas_por_ciclo.add(m)
            continue
        if minimas[y] == m:
            sin_visita.add(m)
        if r < y.bit_length():
            censuradas.add((m, y))
    return sin_visita, censuradas, infinitas_por_ciclo


def verificar_muestra(x, minimas, ganadoras, maximos):
    real, candidatas, ciclicas = originales(x)
    por_origen = {m for m, y in candidatas if minimas[y] == m}
    por_blanco, solo_ganancias = set(), 0
    excepciones = []
    for y in range(2, 2 * x + 1, 2):
        a, b, g = minimas[y], ganadoras[y], maximos[y]
        if (g < 2) != (y < 2 * a):
            excepciones.append(y)
        if g < 2:
            assert b == a
            if y > 2 and y <= x * g:
                solo_ganancias += 1
        if y < 2 * a and a <= x:
            assert (a, y) in candidatas and a not in por_blanco
            por_blanco.add(a)
    assert excepciones == [2] and por_blanco == por_origen
    s = (2 * x).bit_length() - 1
    assert 0 <= len(por_blanco) - solo_ganancias <= (s + 1) * (2 * s // 3 + 1)
    print(f'X={x}: ausencia real {len(real)}, lista acotada {len(por_blanco)}, '
          f'cuenta sólo por ganancia {solo_ganancias}, incorporadas {len(por_blanco-real)}, '
          f'omitidas {len(real-por_blanco)}, ciclos sin descenso {len(ciclicas)}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--cortes', type=int, nargs='+', required=True)
    args = ap.parse_args()
    if min(args.cortes) < 2:
        ap.error('Cada corte debe ser al menos dos.')
    print('Grados que requieren bordes físicos por debajo de 128:', verificar_separaciones(512))
    minimas, ganadoras, maximos = censar_llegadas(max(128, 2 * max(args.cortes)))
    verificar_bordes()
    for x in args.cortes:
        verificar_muestra(x, minimas, ganadoras, maximos)
