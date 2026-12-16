"""Contraste por residuos físicos, palabras formales y bordes de las cotas."""
from argparse import ArgumentParser
from fractions import Fraction as F
from math import comb
from pathlib import Path

from visitas_tres import PASO, leer


def paso(n):
    return (3*n+1)//2 if n % 2 else n//2


def palabra(n, h):
    w = 0
    for _ in range(h):
        w += n % 2
        n = paso(n)
    return n, w


def salidas(d):
    # C de cada palabra formal desde −1, sin exigir legalidad en −1.
    pot = 2**d
    pesos = {}
    for bits in range(pot):
        c = -1
        for i in range(d):
            if bits & (1 << i):
                c = 3*c+(1 << i)
        u = bits.bit_count()
        assert u not in pesos.setdefault(c, {})
        pesos[c][u] = bits
    # Contraste físico en semillas W−1 con W recorriendo todos los restos.
    # El múltiplo impar de W garantiza el mismo formato que 3^s q.
    for q in range(1, pot+1):
        w = 3**(2*d)*q
        x, u = palabra(w-1, d)
        c = x*pot-3**u*w
        assert u in pesos[c]
        assert c % 3 and abs(c)*2**u <= pot*3**u
        if d >= 2:
            assert (c != -1 or u <= 1) and -3*c not in (1+pot, 1+2*pot)
        b = 3**(2*d-1)*q-1
        y, v = palabra(b, d)
        assert (x == y and v == u+1) == (u+1 in pesos[c])
    lista = {c: max(a) for c, a in pesos.items() if max(a) >= d//2}
    buenas = set()
    malas = {}
    for c, u in lista.items():
        r = c*pow(pot, -1, 3) % 3
        i, j = (c-r*pot)//3, 3*c+r*pot
        if max(pesos.get(i, {}), default=-1) < u or max(pesos.get(j, {}), default=-1) <= u+1:
            buenas.add(c)
        else:
            malas[c] = j
    assert len(malas) == len(set(malas.values())) and set(malas.values()) <= buenas
    assert len(lista) >= comb(d, d//2) and len(buenas)*2 >= len(lista)
    print(d, pot, len(pesos), len(lista), len(buenas), len(malas))


def poblacion(ruta, s):
    padres = leer(ruta)
    d = s//4
    mo = 2**(s+d)
    objetivo = pow(3, -s-1, 2**d) << s
    for a, (x, p, _) in padres.items():
        assert palabra(a, 16) == (x, p-2) and 3**p > PASO
        t = (objetivo-x-1)*pow(3, -p, mo) % mo
        n = a+PASO*t
        y = x+3**p*t
        assert y == palabra(n, 16)[0]
        q, resto = divmod(y+1, 2**s)
        assert not resto and q % 2
        z = 3**s*q-1
        assert palabra(y, s) == (z, s)
        v = palabra(z, d)
        assert z % 4 == 2 and v == ((3**(s+1)*q-1)//2**d, 1)
        c = v[0] % 3
        assert c == 2-d % 2 and 2**d*(v[0]//3) == 3**s*q-(1+c*2**d)//3
    print('Salida PI y pares, s, d y padres', s, d, len(padres))


def revisar(ruta, tope, racha):
    assert 2 <= tope <= 24 and racha >= 200
    print('d, palabras, términos, candidatos, seleccionados y rechazados')
    for d in range(2, tope+1, 2):
        salidas(d)
    for s in range(racha, racha+4):
        poblacion(ruta, s)
    assert 24000*F(27, 32)**100 < F(11, 10000)
    for h in range(256, 4097):
        l = (h+31)//32
        d = 2*((h+l+1)//2)
        s = 2*h-l+1
        assert 64*d <= 4**l and 8*s >= 15*d
        a = F(32, 3)*2**(d//2)*F(3, 4)**(s-d//2)
        assert a < F(1, 20000) and 96000*a*a < F(1, 200)
    print('Márgenes del recorte hasta h=4096 correctos')


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--ruta', type=Path, required=True)
    p.add_argument('--tope', type=int, required=True)
    p.add_argument('--racha', type=int, required=True)
    revisar(**vars(p.parse_args()))
