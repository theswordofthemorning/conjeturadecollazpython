"""Inversiones a las bandas sobre las clases originales por separación de potencias."""
from argparse import ArgumentParser
from bisect import bisect_right
from functools import lru_cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from potenciasVisita import camino, supervivientes, MINIMO

TRES = [3**i for i in range(1025)]


@lru_cache(maxsize=None)
def relojes(j, u, plazo):
    guia = {}
    # lambda = 2^(d-j) 3^(w-p), margen para cualquier elevación usada.
    for dif in range(j, -u-1, -1):
        for k in range(-j, plazo-j):
            a = TRES[max(dif, 0)] << max(k, 0)
            b = TRES[max(-dif, 0)] << max(-k, 0)
            if a > b:
                assert a*MINIMO > b*(MINIMO+plazo)
            elif 3*a < 2*b:
                assert 3*a*(MINIMO+1024) < 2*b*MINIMO
            else:
                assert dif not in guia
                if a < b:
                    assert a*(MINIMO+1024) < b*MINIMO
                guia[dif] = k+j
    return guia


def sitios(cima, p, d):
    # Se prueba hasta p+2 entradas previas. Si el reloj permite
    # dieciséis pasos se salta por clases de prefijos no decrecientes.
    if d < 16:
        yield from range(cima, cima-p-3, -1)
        return
    a = supervivientes()
    q = (cima & 65535)+65536
    i = bisect_right(a, q)-1
    while i >= 0 and q-a[i] <= p+2:
        yield cima-q+a[i]
        i -= 1


def por_rachas(y, d, p, x):
    while d:
        b = y & 1
        t = y+b
        n = min(d, (t & -t).bit_length()-1)
        d -= n
        p -= b*n
        y = (t >> n)*TRES[b*n]-b
        if y < x or p > d:
            return None
    return y, -p


def evaluar(x, j, u, plazo=620):
    ruta, w = camino(x, j)
    z = ruta[-1]
    assert x >= MINIMO and 2*(w+u) < plazo <= 1024 and (z << j) >= TRES[w]*x
    assert ((z+1) << j) <= TRES[w]*(x+1024)
    if TRES[w] < (1 << j):
        assert 0 < z < x
        return w, 0, 0, 0, 0, 1, z
    for delta, d in relojes(j, u, plazo).items():
        p = w-delta
        if not 0 < p <= d < 2*p:
            continue
        r = ((z+1) << d)//TRES[p]
        for y in sitios(min(x-1, r), p, d):
            if not y % 2 or 3*y+1 < 2*x:
                continue
            recorrido = por_rachas(y, d, p, x)
            if recorrido is None:
                continue
            V, h = recorrido
            if h >= 0 and TRES[h]*(z+1)-(1 << h) <= V < TRES[h]*(z+1):
                return w, max(0, -delta-2), p, d, h, TRES[h]*(z+1)-V, y
    return w, u-1, -1, -1, -1, -1, 0


def comprobar(op):
    datos = []
    u = 2+op.tritos
    abiertas = {r['padre']: r['finito'] for r in leer(op.perfil)}
    for f in leer(op.minimos):
        r = f['padre']
        x = r+589824*f['t']
        inicio = evaluar(x, op.fecha, u)
        datos.append((r, 1, *inicio))
        if inicio[1] >= abiertas[r]:
            continue
        # Recorrer los parámetros y recuperar la palabra realizada.
        for n in range(1, op.bits+1):
            for k in range(1 << n):
                a = x+(TRES[u]*k << op.fecha)
                ruta, _ = camino(a, op.fecha+n)
                codigo = 1
                for z in ruta[op.fecha:-1]:
                    codigo = 2*codigo+z%2
                datos.append((r, codigo, *evaluar(a, op.fecha+n, u)))
    escribir(op.salida, 'padre nodo w nivel p d h M y', sorted(datos))
    print('Potencias', len(datos))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('minimos', 'perfil', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    for c in ('fecha', 'tritos', 'bits'):
        p.add_argument('--'+c, type=int, required=True)
    comprobar(p.parse_args())
