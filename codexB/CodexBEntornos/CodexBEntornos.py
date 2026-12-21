"""Codex B. Cotas exactas para las exclusiones ternarias de F4-314."""
from argparse import ArgumentParser
from collections import defaultdict
from csv import DictReader
from fractions import Fraction as F
from pathlib import Path


def leer(p):
    with p.open() as f:
        for fila in DictReader(f):
            yield {k: int(t) for k, t in fila.items()}


def precio(x, j, z, w):
    y, p = x, 0
    for _ in range(j):
        p += y % 2
        y = (3*y+1 if y%2 else y)//2
    assert y == z and p == w and 3**w > 2**j and z > 2
    return F((z+1) << j, 3**w)


def cotas(fichero):
    numeros = defaultdict(list)
    for l in fichero.read_text().splitlines():
        k, i, p, n, g = map(int, l.split())
        assert g == 3**p << (k-i) and n > 0 and 0 < g <= 2**k
        numeros[k].append((n, g))
    for k, v in sorted(numeros.items()):
        assert sum(n for n, g in v) == 2**(k-1)
        s = sum(n*g for n, g in v)
        t = sum(n*g*g for n, g in v)
        yield k, s, t, v


def elegir(tabla, techo):
    c = []
    for k, s, t, filas in tabla:
        m = techo-k
        h = F(9*m*s+16*t, 12*m*m << (2*k))
        c.append((h, k, s, t, filas))
    h, k, s, t, filas = min(c)
    m = techo-k
    # Suma alternativa con los mínimos en forma de fracción.
    a = F(3, 4*m)
    b = F(4 << k, 3*m*m)
    assert h == sum(F(n, 2**k)*(a*F(g, 2**k)+b*F(g*g, 4**k)) for n, g in filas)
    print('B', techo, 'K', k, 'N1', s, 'N2', t)
    print('Factor', h)
    return h


def acotar(rotulo, t, cifras, cantidad):
    u = 10**cifras
    n = t.numerator*u//t.denominator+1
    assert (n-1)*t.denominator <= t.numerator*u < n*t.denominator
    assert 0 < t < F(cantidad, 10**9)
    print(rotulo, 'pérdida inferior a', n, '/', u, 'y a', cantidad, 'por mil millones')


def hacer(tabla, e):
    a = [precio(t['x'], t['j'], t['z'], t['w']) for t in leer(e/'primerGlobal/bandas.csv') if t['S']]
    assert len(a) == 4
    p = {}
    for v in leer(e/'118.csv'):
        x = v['representante']
        assert x == v['padre']+589824*v['primer_t']
        assert v['padre'] not in p
        p[v['padre']] = precio(x, 16, v['destino16'], v['peso16'])
    assert len(p) == 6800
    s = sum(y*y for y in p.values())
    assert s == F(sum(int(y*3**16)**2 for y in p.values()), 3**32)
    print('Suma de los 6800 cuadrados de costes', s)
    h = elegir(tabla, 2**71)
    acotar('6800 a la vez, j=16', h*s, 15, 4)
    assert h*s < F(3548, 10**12)
    for y, j, c in zip(a, (389, 396, 430, 440), (3146, 3146, 7282, 16949), strict=True):
        acotar('j='+str(j), h*y*y, 15, c)
    # Uso exclusivo de los barridos locales de Astra en este último ejemplo.
    h = elegir(tabla, 2788009001)
    acotar('Padre 27, j=16', h*p[27]**2, 15, 100)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument('--tabla', type=Path, required=True)
    p.add_argument('--evidencia', type=Path, required=True)
    if not __debug__:
        p.error('Se requieren comprobaciones activas')
    op = p.parse_args()
    hacer(list(cotas(op.tabla)), op.evidencia)
