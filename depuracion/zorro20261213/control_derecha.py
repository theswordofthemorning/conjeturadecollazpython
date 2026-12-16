"""Control independiente de mínimos y de la banda necesaria para todo i≥1."""
from argparse import ArgumentParser
from bisect import bisect_right
from hashlib import sha256
from pathlib import Path


def iterar(x, d):
    peso = 0
    for _ in range(d):
        peso += x % 2
        x = x//2 if x % 2 == 0 else (3*x+1)//2
    return x, peso


def recorrer(filas, tope, reloj):
    umbrales = [20*3**w for w in range(reloj+1)]
    posibles = 0
    for b in range(1, tope+1):
        z, impares = b, 0
        for d in range(reloj):
            if z < 3:
                break
            w = bisect_right(umbrales, z)-1
            if w >= 0 and z+(w > 0) < 21*3**w:
                r = impares-w-4
                if (r, 0) in filas:
                    posibles += 1
                    if w == 0:
                        assert d >= filas[r, 0][0], (r, d, b, z)
                    assert d >= filas[r, 1][0], (r, d, b, z)
            if z & 1:
                z += (z << 1)+1
                impares += 1
            z >>= 1
    return posibles


def probar(fichero, maximo, cota):
    datos = fichero.read_text(encoding='utf-8').splitlines()
    assert datos[0] == 'r i D b C j k l' and len(datos) == 2*maximo-1
    print('sha256', sha256(fichero.read_bytes()).hexdigest())
    filas = {}
    tope, reloj = 0, 0
    for linea in datos[1:]:
        r, i, d, b, c, j, k, l = map(int, linea.split())
        assert 2 <= r <= maximo and i in (0, 1) and (r, i) not in filas
        assert 0 <= l < k and k % 3**r == 0 and (81*k+21) % 2**i == 0
        assert c == 20 or (i == 1 and c == 61)
        assert b > 0 and iterar(b, d) == (c, r+4+(c == 61))
        assert iterar(81*l+20, j)[0] == iterar(81*k+20, i)[0]
        n = j-i-d
        assert n >= 1 and 2**(j-i) < 3**(n+r+4) and 2**(j-i-1) >= 3**(n+r+3)
        assert 26*3**(r+4) <= 21*2**d
        tope = max(tope, 21*2**(d-1)//3**(r+4)-1)
        reloj = max(reloj, d)
        filas[r, i] = (d, j)
    assert tope <= cota
    print('Filas', len(filas), 'tope de B', tope, 'D máximo', reloj)
    print('Casos en la banda necesaria al contrastar plazos menores', recorrer(filas, tope, reloj))
    mejoras = [(r, filas[r, 0], filas[r, 1]) for r in range(2, maximo+1)
               if filas[r, 1][1] < filas[r, 0][1]]
    print('Mejoras en j al pasar de i=0 a i=1', len(mejoras))
    print('r (D0, j0) (D1, j1)')
    for fila in mejoras:
        print(*fila)
    assert iterar(587, 4)[0] == 81*12+20 and iterar(2126, 6)[0] == 81*33+20
    assert iterar(81*1399+20, 11)[0] == 81*1494+20
    print('Bordes r=1 con k=12 y 33, r=2 con k=1494, correctos.')


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--fichero', required=True, type=Path)
    p.add_argument('--maximo', required=True, type=int)
    p.add_argument('--cota', required=True, type=int)
    a = p.parse_args()
    if not __debug__ or a.maximo < 2 or a.cota < 1:
        p.error('Usar comprobaciones activas y cotas positivas.')
    probar(**vars(a))
