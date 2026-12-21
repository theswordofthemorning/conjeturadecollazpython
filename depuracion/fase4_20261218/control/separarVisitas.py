"""Contraste por separación de potencias, rachas de bits y elevación sucesiva."""
from argparse import ArgumentParser
from bisect import bisect_right
from csv import DictReader, writer
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from potenciasVisita import MINIMO, camino, supervivientes


TRES = tuple(3**i for i in range(1025))


@lru_cache(maxsize=None)
def coeficientes(u):
    fechas = {}
    for delta in range(900, -u-1, -1):
        # λ=2^(d-j)·3^delta. Hallar el mayor d para el que λ<=1.
        a = TRES[max(0, delta)]
        b = TRES[max(0, -delta)]
        e = a.bit_length()-1 if delta >= 0 else 1-b.bit_length()
        while (a << max(0, -e)) > (b << max(0, e)):
            e += 1
        m = a << max(0, -e)
        n = b << max(0, e)
        assert m <= n < 2*m
        # Con 2λ no alcanza la exigencia incluso con redondeo.
        assert 2*m*(MINIMO-2) > n*(MINIMO+512)
        if m < n:
            assert m*(MINIMO+1000) < n*MINIMO
        if 3*m < 2*n:
            assert 3*m*(MINIMO+1000) < 2*n*MINIMO
        else:
            fechas[delta] = e
    return fechas


def vale(y, x, l, p, z):
    while l:
        if y & 1:
            m = y+1
            d = min(l, (m & -m).bit_length()-1)
            y = (m >> d)*TRES[d]-1
            p -= d
        else:
            d = min(l, (y & -y).bit_length()-1)
            y >>= d
        l -= d
        if y < x or p < 0 or p > l:
            return False
    return y == z and p == 0


def fecha(x, j, z, w, u):
    if z < x:
        assert TRES[w] < 1 << j
        return 0, 0, z
    assert x >= MINIMO and w+u < 1024 and w <= 900
    assert (x-2)*TRES[w] <= z << j <= (x+1000)*TRES[w]
    libres = supervivientes()
    for delta, e in coeficientes(u).items():
        p, l = w-delta, j-e
        if not 0 < p <= l < 2*p:
            continue
        mayor = (z << l)//TRES[p]
        inferior = max(mayor-p//2, (2*x+1)//3)
        superior = min(mayor, x-1)
        if l < 16:
            for a in range(superior, inferior-1, -1):
                if a & 1 and vale(a, x, l, p, z):
                    return p, l, a
        else:
            m = (superior & 65535)+65536
            k = superior-m
            i = bisect_right(libres, m)-1
            while i >= 0 and libres[i]+k >= inferior:
                a = libres[i]+k
                if vale(a, x, l, p, z):
                    return p, l, a
                i -= 1
    return -1, -1, 0


def alzar(x, j, z, w, u, bits):
    incremento = TRES[u] << j
    arriba = TRES[w+u]
    for b in bits:
        if z % 2 != b:
            x += incremento
            z += arriba
        assert z % 2 == b
        if b:
            z = 3*z+1
            arriba *= 3
            w += 1
        incremento *= 2
        z //= 2
        j += 1
    return x, j, z, w


def calcular(op):
    u = op.tritos+2
    coeficientes(u)
    with op.minimos.open(encoding='utf-8') as f, op.salida.open('w', encoding='utf-8', newline='') as g:
        out = writer(g, lineterminator='\n')
        out.writerow('padre cero n j w x z pD dD yD pL dL yL pR dR yR'.split())
        for a in DictReader(f):
            r = int(a['padre'])
            x = r+int(a['t'])*9*65536
            ruta, w = camino(x, op.fecha)
            assert min(ruta) == x
            colas = [[], [1]*op.unos]
            if r == 138399:
                colas.append([0]+[1]*op.unos)
            if r == 248511:
                colas.append([1])
            for bits in colas:
                y, j, z, v = alzar(x, op.fecha, ruta[-1], w, u, bits)
                valores = [r, bits.count(0), bits.count(1), j, v, y, z]
                for d, q in ((z, v), ((z-z%3)//3, v-1), (3*z+z%3, v+1)):
                    valores.extend(fecha(y, j, d, q, u))
                out.writerow(valores)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('minimos', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    for campo in ('fecha', 'tritos', 'unos'):
        p.add_argument('--'+campo, type=int, required=True)
    calcular(p.parse_args())
