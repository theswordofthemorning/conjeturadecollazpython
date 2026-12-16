"""Paso 16 y tres sitios. Invertir hasta agotar el factor de tres común
y reutilizar la lista de primeras visitas por cada término independiente."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json

from dos_destinos import criba, RESTOS

PASO = 9 << 16


def nucleos(n, x, p, k):
    # Al término del prefijo, U=u+2^(16+l)t=(2^l n(t)+c)/9.
    # Si ya llega un menor de la progresión completa se devuelve None.
    tope = (3**k).bit_length()-1+16-(k-2)
    pendientes = [(x, p, 0)]
    lista = []
    while pendientes:
        v, e, j = pendientes.pop()
        pendiente = (1 << j)*3**e
        assert 0 < v < pendiente
        if pendiente <= PASO:
            if v < n:
                return None
            assert pendiente == PASO
        if j+e > tope:
            continue
        if not e:
            assert j >= 20
            lista.append((j-16, 9*v-(n << (j-16))))
        elif v % 3:
            for i in range(1+(v % 3 == 1), tope-j-e+2, 2):
                numerador = (v << i)-1
                assert numerador % 3 == 0
                pendientes.append((numerador//3, e-1, j+i))
    return lista


def prolongar(l, k):
    # m=(2^j U+c)/3^s. La última inversión de cada palabra es impar.
    fin = (3**k).bit_length()-1-l
    pila = [(0, 0, 0)]
    while pila:
        j, s, c = pila.pop()
        if 2**(l+j) < 3**(s+2):
            modulo = 3**(s+2)
            yield modulo, -9*c*pow(2**(l+j), -1, modulo) % modulo
        elif s+2 < k:
            for i in range(1, fin-j-(k-2-s)+2):
                pila.append((j+i, s+1, (c << i)-3**s))


def leer(ruta):
    filas = {}
    with (ruta / 'ramas_impares_20261215.jsonl').open(encoding='utf8') as archivo:
        for linea in archivo:
            h, n, y, p, izq = json.loads(linea)
            if h == 16:
                assert n not in filas and n % 9 in RESTOS
                filas[n] = y, p, bool(izq)
    assert len(filas) == 6800
    return filas


def medir(ruta, k, salida):
    assert 4 <= k <= 16
    _, tabla = criba(k)
    total = 3**(k-2)
    base = {r: bytearray(total) for r in RESTOS}
    for e, r in tabla:
        base[r % 9][r//9::3**(e-2)] = bytes([1])*3**(k-e)
    previas = {r: sum(valores) for r, valores in base.items()}

    @lru_cache(None)
    def nuevas(l, c):
        ajuste = pow(2**l, -1, 3**k)*c
        antiguos = base[-ajuste % 9]
        nuevos = set()
        for modulo, a in palabras(l):
            b = (a-ajuste) % modulo
            assert b % 9 == -ajuste % 9
            for t in range(b//9, total, modulo//9):
                if not antiguos[t]:
                    nuevos.add(t)
        return nuevos

    @lru_cache(None)
    def palabras(l):
        return list(prolongar(l, k))

    def destinos(n, x, p):
        lista = nucleos(n, x, p, k)
        if lista is None:
            return None
        cubiertas = set()
        for l, c in lista:
            assert ((n << l)+c) % 9 == 0
            cubiertas.update(nuevas(l, c))
        return cubiertas

    casos = Counter()
    with salida.open('w', encoding='utf8') as archivo:
        for n, (x, p, izquierda) in sorted(leer(ruta).items()):
            centro = destinos(n, x, p)
            derecho = destinos(n, 3*x+x % 3, p+1)
            assert centro is not None and derecho is not None
            if derecho:
                izquierdo = destinos(n, x//3, p-1)
                assert (izquierdo is None) == izquierda
                if izquierdo is not None:
                    derecho.intersection_update(izquierdo)
            derecho.difference_update(centro)
            print(n, previas[n % 9], len(centro), len(derecho), file=archivo)
            casos[n % 9] += len(centro)+len(derecho)
    print('Cifras, fórmulas y nuevas por resto', k, nuevas.cache_info().currsize, sorted(casos.items()))


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--ruta', required=True, type=Path)
    p.add_argument('--k', required=True, type=int)
    p.add_argument('--salida', required=True, type=Path)
    medir(**vars(p.parse_args()))
