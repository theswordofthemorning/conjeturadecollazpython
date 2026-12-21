"""Codex B. Segunda cota de masa con el último paso forzado y el primer cruce."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from fractions import Fraction as F
from math import comb
from pathlib import Path


def medir(q, D, L):
    # Cada número d de impares permite a lo sumo una fecha t de primer cruce.
    res = []
    a_cubrir = F(81, 4**q)
    largos = F()
    cortas = 0
    for d in range(1, L+1):
        t = (3**(d+2)).bit_length()-1-q
        if t > L:
            break
        if t < d:
            continue
        n = comb(t-1, d-1)
        for k, u, m in res:
            n -= m*comb(t-u-1, d-k-1)
        assert n >= 0
        if n == 0:
            continue
        res.append((d, t, n))
        a_cubrir -= F(n*3**(d+4), 4**(q+t))
        if d > D:
            largos += F(n, 3**d)
        else:
            cortas += n
    assert a_cubrir >= 0
    return cortas, largos + a_cubrir


def revisar(op):
    Q, D, L = op.corte, op.tritos, op.pasos
    conteo = Counter()
    for v in op.datos.read_text().splitlines():
        a, q, b, k, m, l = map(int, v.split())
        assert 4 <= q <= Q and k+2 <= q and 1 <= m <= 2**k
        conteo[a,q] += 1
    with (op.salida/'filas.csv').open() as f:
        cantidades = {(int(r['padre'])%9, int(r['q'])):int(r['palabras']) for r in DictReader(f)}
    prueba = {q:medir(q, D, L) for q in range(4,Q+1)}
    with (op.salida/'medidas.csv').open() as f:
        for r in DictReader(f):
            a, n = int(r['a']), int(r['descartadas'])
            extension = F(9*(a+1), 2**(Q+1))
            a0, a1 = 1-extension, 1-extension-F(n,3**D)
            for q in range(4,Q+1):
                inicial, tasa = prueba[q]
                assert cantidades[a,q] == inicial
                a0 -= conteo[a,q]*F(81,4**q)
                a1 -= conteo[a,q]*tasa
            a2 = 1-F(n,3**D)
            for k,v in (('basica12',a0),('inferior12',a1),('superior12',a2)):
                c = F(int(r[k]),10**12)
                error = v-c if k != 'superior12' else c-v
                assert 0 < error < F(1,10**12)
            print(r['padre'], 'comprobados los tres límites')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for t in ['tritos', 'corte', 'pasos']:
        p.add_argument('--'+t, type=int, required=True)
    for t in ['datos', 'salida']:
        p.add_argument('--'+t, type=Path, required=True)
    if not __debug__:
        p.error('se requieren comprobaciones')
    revisar(p.parse_args())
