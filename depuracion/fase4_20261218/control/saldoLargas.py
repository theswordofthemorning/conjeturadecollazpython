"""Sumar las tres marcas en las firmas de la nueva frontera."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer
from saldoImpar import combinar, GRUPO


def sumar(op):
    f = op.datos
    filas = []
    n = 0
    with (f/'claves').open() as c, (f/'prefijos').open() as p:
        for u, v in zip(c, p, strict=True):
            a, k = map(int, u.split())
            x, d, l, r = map(int, v.split())
            assert x == a and a % 65536 == 65535 and a < 2**op.fecha
            assert 0 < d <= 2**(389-op.fecha)
            assert 0 <= l <= d and 0 <= r <= d
            assert l+r-d in (0, 2)
            if k == len(filas):
                filas.append([0, 0, 0])
            filas[k][0] += d
            filas[k][1] += l
            filas[k][2] += r
            n += 1
    print('Prefijos', n, 'firmas', len(filas), flush=True)
    antes = {(v['padre'], v['nivel']): v['abiertas'] for v in leer(op.previo)}
    saldo = []
    with (f/'ta').open() as g:
        for padre in GRUPO:
            total = [0]*15
            for d, l, r in filas:
                a = list(map(int, next(g).split()))
                assert len(a) == 45
                for b in range(15):
                    cl, cr, clr = a[3*b:3*b+3]
                    assert 0 <= clr <= min(cl, cr) <= max(cl, cr) <= cl+cr-clr <= 3**b
                    total[b] += r*cl + l*cr - (l+r-d)*clr
            for b, t in enumerate(total):
                z = antes[padre, b]
                assert 0 < t <= z
                saldo.append((padre, b, z, t, z-t, 3**b << 373))
                if b in (0, 14):
                    print(padre, b, 'ganan', z-t, 'resto x10^15', 10**15*t//(3**b << 373), flush=True)
        assert not g.read()
    combinar(op.previo, saldo, op.salida, op.salida/'detalle')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--fecha', type=int, required=True)
    for s in ('datos', 'previo', 'salida'):
        p.add_argument('--'+s, type=Path, required=True)
    sumar(p.parse_args())
