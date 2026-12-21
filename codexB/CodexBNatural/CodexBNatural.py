"""Codex B. Cota en enteros con reloj del socio completamente libre."""
from fractions import Fraction as F
from math import comb, floor, ceil
from csv import DictReader
import argparse
from pathlib import Path
import re

K, J, U = 1005, 389, 389
M = 2**J*3**U
X = 1007*M
P = 589824
RUTA = Path(__file__).resolve().parent


def peso():
    """Palabras que satisfacen 2^i <= 2*3^w en todos los prefijos."""
    v = [1]
    n = [1]
    minimo = 0
    for i in range(1, K+1):
        while 2*3**minimo < 2**i:
            minimo += 1
        assert 2*3**minimo >= 2**i and (minimo == 0 or 2*3**(minimo-1) < 2**i)
        v = [0]*minimo + [v[w]+(v[w-1] if w else 0) for w in range(minimo, i)] + [1]
        n.append(sum(v))
    return n


def fallos():
    """Resta las palabras agrupadas por su primer fallo, con sufijo libre."""
    caidas = []
    s = [1]
    for j in range(1, K+1):
        w = next(v for v in range(j+1) if 2*3**v >= 2**j)-1
        n = 0
        if w >= 0:
            # El primer fallo sólo es posible con exactamente w impares.
            n = comb(j, w)-sum(a*comb(j-i, w-p) for i, p, a in caidas)
            assert n >= 0
            if n:
                assert 2*3**w >= 2**(j-1)
                caidas.append((j, w, n))
        s.append(2*s[-1]-n)
    return s


def dec(q, arriba=False):
    e = (ceil if arriba else floor)(10**21*q)
    return f'{e//10**12}.{e%10**12:012d}'


def main():
    assert __debug__
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--saldo", type=Path, help="saldo.csv de la tanda F4-294")
    opciones = parser.parse_args()
    n = peso()
    assert n == fallos()
    for k in range(17):
        c = 0
        for z in range(2**k):
            x, w = z, 0
            for j in range(1, k+1):
                w += x % 2
                x = (3*x+1)//2 if x % 2 else x//2
                if 2*3**w < 2**j:
                    break
            else:
                c += 1
        assert c == n[k]
    lean = (RUTA/'CodexBNatural.lean').read_text()
    t = re.search(r'def N0 : Nat :=\s+(\d+)', lean)
    assert t and int(t[1]) == n[K]
    assert J <= K and 2**K < 2*M and X >= M*(K+1) and 2**K*K < X
    assert 2950 == ceil(F(2*X, 2**K)) and X % P == 0
    perdida = (K-J+1)*2950*n[K]
    neta = F(P*perdida, X)
    assert neta < F(573, 10**12)
    print('Perfiles por peso y primer fallo, coincidencias', len(n))
    print('Control directo con enteros hasta longitud 16')
    print('X', X)
    print('Recuento del perfil en 1005', n[K])
    print('Perdida maxima relativa al padre por mil millones', dec(neta, True))
    print('Padre S_min_ppb H_mayor_que_389_min_ppb')
    datos = (RUTA.parent/'CodexBInfinito'/'CodexBFracciones.txt').read_text().splitlines()
    resumen = {}
    for a, l in zip([1, 4, 5, 7, 8], datos[1:], strict=True):
        r = 65536*a-1
        assert int(l.split()[0]) == r
        s = F(l.split()[-1])
        assert F(101194, 10**12) < s and s-neta > F(100621, 10**12)
        print(r, dec(s), dec(s-neta))
        resumen[r] = tuple(map(F, l.split()[1:]))
    if opciones.saldo is None:
        return
    print('Padre S_min_ppb_cruce H_mayor_que_389_min_ppb_cruce')
    filas = list(DictReader(opciones.saldo.read_text().splitlines()))
    total = F(0)
    for (r, (corta, alta, actual, libre)), l in zip(resumen.items(), filas, strict=True):
        d = {k:F(x) for k,x in l.items()}
        assert d['padre'] == r and d['columnas'].denominator == 1
        beta = d['base'] - d['largo']
        f = d['columnas']/3**14
        assert beta > 0 and beta*f-corta == actual
        assert d['anterior'] == beta*f-d['corto']
        assert d['mejorado'] == beta*f-d['cruzado']
        coste = beta*d['cero']+d['otros']+d['base']*d['cola']
        assert d['mejorado']-coste == d['libre']
        saldo = beta*f - min(corta, d['cruzado']) - coste
        assert saldo >= max(libre, d['libre'])
        total += saldo
        print(r, dec(saldo), dec(saldo-neta))
    print('Promedio de los cinco tras una sola resta', dec((total-neta)/5))


if __name__ == '__main__':
    main()
