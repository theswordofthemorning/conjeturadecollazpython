"""Cotejo de las visitas a los mínimos por separación de potencias."""
from argparse import ArgumentParser
from bisect import bisect_right
from csv import DictReader, writer
from functools import lru_cache
from pathlib import Path


MINIMO = 10**9
POTENCIA = [3**i for i in range(512)]


def camino(y, l):
    u = [y]
    w = 0
    for _ in range(l):
        b = y & 1
        y = (y + b*(y+y+1)) >> 1
        w += b
        u.append(y)
    return u, w


@lru_cache(maxsize=1)
def supervivientes():
    # En los primeros 16 pasos el error de una ruta con todos sus
    # sitios posteriores al inicial >= x no cubre la distancia a uno.
    for i in range(1, 17):
        for w in range(i+1):
            if POTENCIA[w] < 2**i:
                assert POTENCIA[w]*(MINIMO+16) < (1 << i)*MINIMO
    a = []
    for u in range(65536):
        n, p = u, 0
        for i in range(1, 17):
            p += n & 1
            if POTENCIA[p] < 2**i:
                break
            n = (n*3+1 if n & 1 else n) >> 1
        else:
            a.append(u)
    return a + [u+65536 for u in a]


@lru_cache(maxsize=None)
def desfases(j, tritos):
    # i=j-l, delta=w-p. Se prueban los extremos con margen uniforme.
    tabla = {}
    for delta in range(j, -3-tritos, -1):
        a, b = POTENCIA[max(0, -delta)], POTENCIA[max(0, delta)]
        for i in range(j-1022, j+1):
            m, n = a << max(i, 0), b << max(-i, 0)
            if m*(MINIMO+512) >= n*MINIMO and 2*m*MINIMO <= 3*n*(MINIMO+512):
                assert n <= m and 2*m <= 3*n and delta not in tabla
                tabla[delta] = i
    return tabla


def cercanos(r, p, l):
    if l < 16:
        yield from range(r, r-p//2-1, -1)
        return
    a = supervivientes()
    u = 65536+(r & 65535)
    i = bisect_right(a, u)-1
    while i >= 0 and a[i] >= u-p//2:
        yield r-u+a[i]
        i -= 1


def probar(x, j, b):
    ruta, w = camino(x, j)
    z = ruta[-1]
    assert x >= MINIMO and min(ruta) == x and w+2+b < 512
    for delta, i in desfases(j, b).items():
        p, l = w-delta, j-i
        if not 0 < p <= l <= 2*p:
            continue
        r = (z << l)//POTENCIA[p]
        for y in cercanos(r, p, l):
            if y >= x or y & 1 == 0:
                continue
            n, q = y, 0
            for k in range(l):
                q += n & 1
                n = (3*n+1 if n & 1 else n) >> 1
                if n < x or q > p or q+l-k-1 < p:
                    break
            else:
                if n == z and q == p:
                    socio = camino(y, l)[0]
                    a = max(i, 0)
                    while ruta[a] != socio[a-i]:
                        a += 1
                    return w, z, p, l, y, a, a-i, max(0, -delta-2)
    return w, z, -1, -1, 0, -1, -1, -1


def cotejar(tabla, salida, j, b):
    with tabla.open(encoding='utf-8') as f, salida.open('w', encoding='utf-8', newline='') as g:
        out = writer(g, lineterminator='\n')
        out.writerow('padre t origen peso destino p d socio j0 d0 tritos'.split())
        for fila in DictReader(f):
            r, t = int(fila['padre']), int(fila['t'])
            x = r+9*65536*t
            out.writerow([r, t, x, *probar(x, j, b)])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for nombre in ('tabla', 'salida'):
        p.add_argument('--'+nombre, type=Path, required=True)
    for nombre in ('fecha', 'tritos'):
        p.add_argument('--'+nombre, type=int, required=True)
    op = p.parse_args()
    cotejar(op.tabla, op.salida, op.fecha, op.tritos)
