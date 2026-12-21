"""Cálculo de reserva por rachas de potencias y masas de inversión por peso."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from potenciasBandas import camino, relojes, sitios, por_rachas

TRES = [3**n for n in range(768)]


def prohibidas(x, j, u, z, w):
    # Versión por precios del control de F4-271, con una única excepción
    # para M=1 en índices estrictamente positivos.
    ruta, peso = camino(x, j)
    assert x >= 10**9 and min(ruta) == x and ruta[-1] == z and w == peso
    assert (z+1) << j <= (x+1024)*TRES[w] and 0 < 2*(w+u) < 620
    for delta, d in relojes(j, u, 620).items():
        p = w-delta
        if not 0 < p <= d < 2*p:
            continue
        r = ((z+1) << d)//TRES[p]
        for y in sitios(min(x-1, r), p, d):
            if not y % 2 or 3*y+1 < 2*x:
                continue
            fila = por_rachas(y, d, p, x)
            if fila is None:
                continue
            V, h = fila
            M = TRES[h]*(z+1)-V
            if 1 <= M <= 2**h and (not h or M > 1 and z % 3 == 2):
                yield d, y, p, h, M


@lru_cache(maxsize=None)
def rachas(j, u, k):
    a = 1
    while 2**a < TRES[u]:
        a += 1
    a += k
    d = j+a
    # Al final de cada racha de ceros se exige una altura mínima.
    minima = [0]
    for b in range(1, d+1):
        p = minima[-1]
        if (TRES[p] << a) < TRES[u] << b:
            p += 1
        assert TRES[p] << a >= TRES[u] << b
        minima.append(p)
    return d, minima


def centros(z, w, j, u, k):
    d, minima = rachas(j, u, k)
    mayor = ((z+1) << d)//TRES[w+u]
    # Primera entrada impar del intervalo entero.
    inicio = mayor-(((d+7) << (d-j))//(5*TRES[u]))
    for y in range(inicio | 1, mayor+1, 2):
        r, p, n = y, 0, 0
        while n < d:
            if r & 1:
                a = r+1
                l = min(d-n, (a & -a).bit_length()-1)
                n += l
                p += l
                r = (a >> l)*TRES[l]-1
            else:
                l = min(d-n, (r & -r).bit_length()-1)
                n += l
                if p < minima[n]:
                    break
                r >>= l
        else:
            h = p-w-u
            if h == 0 or h > 0 and z % 3 == 2:
                M = TRES[h]*(z+1)-r
                if 1 <= M <= 2**h and not (h and M == 1):
                    yield y, h, M


@lru_cache(maxsize=None)
def precio(u, a, pasos):
    # Multiplicidades por peso al llegar a cada profundidad por primera vez.
    parciales = [1]
    cargado = Fraction(0)
    for i in range(pasos+1):
        siguientes = [0]*(i+2)
        for p, cantidad in enumerate(parciales):
            if not cantidad:
                continue
            num = 1 << (a+i)
            den = TRES[u+p]
            if num <= den:
                cargado += Fraction(cantidad, TRES[p])
            elif i == pasos:
                cargado += Fraction(cantidad*den**2, TRES[p]*num**2)
            else:
                siguientes[p] += cantidad
                siguientes[p+1] += cantidad
        parciales = siguientes
    return cargado


def comprobar(op):
    tabla = []
    todos = []
    for f in leer(op.entrada):
        r, t, j, w, mod, b, x, z = list(f.values())[:8]
        assert r+589824*t == x and z % 3 == mod
        ruta, peso = camino(x, j)
        assert ruta[-1] == z and w == peso and x == min(ruta)
        for lado, objetivo, q in [('L', z//3, w-1), ('R', 3*z+mod, w+1)]:
            d, y = f['d'+lado], f['y'+lado]
            pasos, imp = camino(y, d)
            assert 0 < y < x and imp == f['p'+lado] <= q
            assert (TRES[q-imp] << d) <= 2**j and pasos[-1] == objetivo
        assert mod in (1, 2) and not list(prohibidas(x, j, b+2, z, w))
        for u in range(2, 3+b):
            precio_total = Fraction(0)
            fila = []
            for k in range(op.cortes):
                d = rachas(j, u, k)[0]
                cantidad = 0
                for y, h, M in centros(z, w, j, u, k):
                    todos.append((r, u, k, y, h, M))
                    cantidad += 1
                precio_total += cantidad*precio(u, d-j, op.inversos)
                fila.append(cantidad)
            a = d+1-j
            cola = Fraction(4*TRES[2*u], 3 << (2*a))+Fraction((d+9)*TRES[u], 5 << a)
            assert precio_total+cola < 1
            tabla.append((r, u, precio_total, cola, 1-precio_total-cola, *fila))
    escribir(op.salida/'centros.csv', 'padre u k entrada h M', todos)
    campos = 'padre u centros cola reserva '+' '.join('n'+str(i) for i in range(op.cortes))
    escribir(op.salida/'costes.csv', campos, tabla)
    print('Contraste de rachas', len(tabla), len(todos))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('entrada', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    for c in ('cortes', 'inversos'):
        p.add_argument('--'+c, type=int, required=True)
    comprobar(p.parse_args())
