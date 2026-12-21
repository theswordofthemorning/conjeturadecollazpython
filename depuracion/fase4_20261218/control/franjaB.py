"""Verificar cada fila elegida desde sus hojas, incluidos los extremos."""
from argparse import ArgumentParser
from bisect import bisect_left
from csv import DictReader
from functools import lru_cache
from pathlib import Path


def leer(p):
    with p.open(encoding='utf-8') as f:
        for q in DictReader(f):
            yield [int(n) for n in q.values()]


class Auditoria:
    def __init__(self, h):
        self.h = h
        pot = [3**i for i in range(2*h+5)]
        # El menor exponente que sobrepasa 2^i, i no negativo.
        self.supera = [1]+[bisect_left(pot, 1 << i) for i in range(1, 2*h+3)]

    def previo(self):
        # Retroceder desde el cargo de C176. Una ranura de bits
        # contiene la suma de los cargos del subárbol de ese peso.
        h, q = self.h, self.supera[self.h]-1
        total = 3*h**2+h*(h+1)
        for t in range(h):
            ancho = h-t+(h+1).bit_length()+1
            fila = 0
            for w in range(min(h-t, self.supera[h+1]-1), -1, -1):
                fila = (fila << ancho)+max(0, w+t+1-q)
            for i in range(h-1, t-1, -1):
                fila += fila >> ancho
                n = min(i-t+1, self.supera[i+1])
                fila %= 1 << (ancho*n)
            total += fila
        return total

    @lru_cache(maxsize=None)
    def capa(self, nivel, k, d, t):
        j = nivel-t
        inferior = max(0, self.supera[nivel-d+t]-t)
        superior = min(j, self.supera[self.h+1]-1)
        # El extremo debe pasar la barrera inferior y la prueba final.
        if j-k+t >= 0:
            inferior = max(inferior, self.supera[j-k+t])
        if inferior > superior:
            return 0
        vivos = [1]*(superior-inferior+1)
        for i in range(j-1, -1, -1):
            a = max(0, inferior-1)
            if i+t >= k:
                a = max(a, self.supera[i+t-k])
            b = min(superior, i, self.supera[i+self.h-j+1]-1)
            if a > b:
                return 0
            anterior = [0, *vivos, 0]
            vivos = [anterior[w]+anterior[w+1]
                     for w in range(1+a-inferior, 2+b-inferior)]
            inferior, superior = a, b
        assert inferior == superior == 0
        return vivos[0]

    def enumerar(self, nivel, k, d, t):
        j = nivel-t
        n = 0
        for v in range(1 << j):
            w = 0
            for i in range(1, j+1):
                w += v % 2
                v //= 2
                if 3**w*2**j <= 2**(i+nivel-k) or 3**w*2**(j-1) >= 2**(i+self.h):
                    break
            else:
                n += (3**(w+t) > 2**(nivel-d+t))
        return n

    def acotar(self, casos, b):
        resultados = {}
        pendientes = set()
        for _, cortes, nivel, k, d, palabras, dato in casos:
            if cortes != b:
                continue
            assert 0 <= nivel <= self.h and nivel not in resultados
            if k == 0:
                assert d == palabras == 0 and dato == 2**nivel-1
            else:
                assert 1 <= d <= k <= nivel
                pendientes.update((nivel-k, nivel-d))
                cuenta = sum(self.capa(nivel, k, d, t) for t in range(k))
                assert cuenta == palabras
                valor = resultados[nivel-d]+nivel*(resultados[nivel-k]+b)+cuenta
                assert valor == dato
            resultados[nivel] = dato
        assert set(resultados) == pendientes | {self.h}
        return resultados[self.h]


def borde(auditoria, ciclos, tramo):
    h = auditoria.h
    for nivel in range(1, h+1):
        for k in range(1, nivel+1):
            for d in range(1, k+1):
                for t in range(k):
                    assert auditoria.capa(nivel, k, d, t) == auditoria.enumerar(nivel, k, d, t)
    periodicos = set()
    for x in range(1, 1 << h):
        y, camino = x, {}
        while y < 1 << h and y not in camino:
            camino[y] = len(camino)
            y = (3*y+1 if y % 2 else y)//2
        if y in camino:
            periodicos.update(list(camino)[camino[y]:])
        assert len(camino) <= tramo
    assert len(periodicos) <= ciclos


def verificar(op):
    filas = list(leer(op.testigos))
    techos = set()
    for h, q, vieja, ciclos, tramo in leer(op.tabla):
        assert h not in techos and 3**q <= 2**h < 3**(q+1)
        techos.add(h)
        auditoria = Auditoria(h)
        casos = [fila for fila in filas if fila[0] == h]
        assert auditoria.acotar(casos, 0) == ciclos
        assert auditoria.acotar(casos, 1) == tramo
        assert auditoria.previo() == vieja
        if h <= op.exhaustivo:
            borde(auditoria, ciclos, tramo)
        auditoria.capa.cache_clear()
        print('Verificado', h, len(casos), flush=True)
    assert techos == {q[0] for q in filas}


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--tabla', type=Path, required=True)
    p.add_argument('--testigos', type=Path, required=True)
    p.add_argument('--exhaustivo', type=int, required=True)
    verificar(p.parse_args())
