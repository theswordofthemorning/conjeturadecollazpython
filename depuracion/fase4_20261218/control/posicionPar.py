"""Dos rachas con un solo par. Se buscan posiciones, nunca parámetros sucesivos."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from intervaloVisita import salto
from inicioDesdeCero import leer, escribir


@cache
def constantes(l, c):
    # Para la segunda vía se usa V=3^m q-1 y se resuelve en q la
    # congruencia anterior a la última racha.
    dos = 1 << (l+1)
    tabla = []
    for k in range(2, l):
        tres = 3**k
        mod = tres*c
        tabla.append((k, tres, mod, pow(dos, -1, mod)))
    return dos, tabla


def soluciones(l, z, c):
    # Vía I. Los coeficientes de la columna CRT se actualizan
    # multiplicando respectivamente por 3 y por 2.
    dos, tabla = constantes(l, c)
    a = -pow(3, -l, dos) % dos
    v = (z+1)*pow(2, -l, c) % c
    inv = pow(c, -1, dos)
    primero = []
    for m in range(1, l-1):
        a = (3*a) % dos
        v = 2*v % c
        k = l-m
        b = v+c*((a-v)*inv % (1 << (m+1)))
        assert b % 2 and b < c << (m+1)
        t, resto = divmod((b << k)-z-1, c)
        assert not resto
        primero.append(t % dos)
    # Vía II. Si la columna empieza por 2^k a, el par da
    #   2^(l+1) q = 3^k (z+1+c t) + 2^k.
    for k, tres, mod, inverso in tabla:
        p = (z+1)*tres + (1 << k)
        q = (p*inverso) % mod
        t, resto = divmod(dos*q-p, mod)
        assert not resto and t % dos == primero[l-k-1]
    t = min(primero)
    m = primero.index(t)+1
    k = l-m
    a, r = divmod(z+c*t+1, 1 << k)
    q, s = divmod(3**k*a+1, 1 << (m+1))
    assert not r and not s and a % 2 and q > 0
    assert salto(z+c*t, l+1) == (3**m*q-1, l)
    return k, m, a, q, t


def rapidas(fechas, salida):
    datos = []
    for j in fechas:
        k, m, a, q, x = soluciones(j+1, 0, 1)
        z, w = salto(x, j+2)
        assert (3**(j-1))*(x+1) < (z+1) << (j-1)
        assert 3**w*(x+1) <= (z+1) << (j+2) < 3**w*(x+2)
        assert x+1 == a << k and 1 < x
        datos.append((j, k, m, a, q, x, z, x.bit_length()))
        print('Fecha', j, 'dos rachas', k, m, 'bits de la cota', x.bit_length())
    escribir(salida/'cimas.csv', 'j k m a q origen altura bits', datos)


def por_padre(padres, minimos, K, salida):
    valores = {v['padre']: v['t'] for v in leer(minimos)}
    raices = [int(s.split()[0]) for s in padres.read_text().splitlines()]
    assert len(set(raices)) == len(raices) == len(valores) == 6800
    grupos = Counter()
    pilotos = []
    for r in raices:
        z, w = salto(r, 16)
        l = (4961*(16+K))//7863+2-w
        assert 11 <= w <= 16 and 3 <= l and l+1 <= K
        k, m, a, q, t = soluciones(l, z, 3**(w+2))
        assert valores[r] <= t < (1 << (l+1))
        x = r+589824*t
        y, v = salto(x, 16)
        assert v == w and y == z+3**(w+2)*t
        exige = False
        for i in range(16, 16+K):
            assert 7863*v > 4961*i and y % 3
            exige |= 7863*(v-1) <= 4961*i
            if y % 3 == 1:
                assert not exige or y % 2
                exige = False
            v += y % 2
            y = (3*y+1 if y % 2 else y)//2
        assert 7863*v > 4961*(16+K)
        grupos[w, l, t.bit_length()] += 1
        if r in (27, 65535, 110127, 212383, 262143, 287983):
            pilotos.append((r, w, l, k, m, a, q, t, valores[r]))
    escribir(salida/'pilotos.csv', 'r w l k m a q testigo minimo', sorted(pilotos))
    escribir(salida/'pesos.csv', 'w l bits casos', [(*g, n) for g, n in sorted(grupos.items())])
    print('Padres', sum(grupos.values()), 'ahorro extremo en bits respecto a 2^l',
          min(l-b for _, l, b in grupos), max(l-b for _, l, b in grupos), flush=True)


def levantar(n, salida):
    datos = []
    k = 1
    for i in range(n+1):
        mod = 1 << (i+3)
        if i and (pow(3, k, mod)*5+1) % mod:
            k += 1 << i
        assert 0 < k < mod//4 and (pow(3, k, mod)*5+1) % mod == 0
        # Hensel por coeficientes de 5 y prueba por el orden de 3.
        assert pow(3, mod//4, mod) == 1
        if i:
            assert pow(3, mod//8, mod) != 1
        if i <= 12:
            assert k == next(p for p in range(1, mod//4, 2) if (5*3**p+1) % mod == 0)
        j = k+i+1
        assert i < 4 or 5*j < 6*(1 << (i+1))
        datos.append((i, k, j))
    escribir(salida/'columna.csv', 'n k j', datos)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--tope-columna', type=int, required=True)
    p.add_argument('--fechas', type=int, nargs='+', required=True)
    for c in ('padres', 'minimos', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    op = p.parse_args()
    levantar(op.tope_columna, op.salida)
    rapidas(op.fechas, op.salida)
    por_padre(op.padres, op.minimos, 373, op.salida)
