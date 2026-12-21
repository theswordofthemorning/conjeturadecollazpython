"""Codex B. Combinar dos cotas por signo en los 433970 prefijos de fecha 36."""
from argparse import ArgumentParser
from collections import Counter
from decimal import Decimal, getcontext
from pathlib import Path
import sys

getcontext().prec = 42


def prefijos(p):
    anterior = 0
    with p.open() as f:
        for linea in f:
            x, u, l, r = map(int, linea.split())
            assert anterior < x < 2**36 and x % 65536 == 65535
            assert 0 <= min(l, r) <= max(l, r) <= u <= l+r and u <= 2**353
            anterior = x
            yield x, u, l, r


def calcular(op):
    c = op.corte
    sys.path.insert(0, str(c.resolve()/'control'))
    from saldoImpar import combinar, GRUPO
    from inicioDesdeCero import leer
    filas = []
    casos = Counter()
    vn = iter(prefijos(op.segunda))
    extra = next(vn, None)
    with (c/'claves').open() as f, (op.salida/'prefijos').open('w') as g:
        for fila, linea in zip(prefijos(op.primera), f, strict=True):
            x, a, b, d = fila
            y, k = map(int, linea.split())
            assert y == x
            while extra and extra[0] < x:
                casos['solo_segunda'] += 1
                extra = next(vn, None)
            p = q = t = 0
            if extra and extra[0] == x:
                p, q, t = extra[1:]
                extra = next(vn, None)
            else:
                casos['solo_primera'] += 1
            l, r = min(b, q), min(d, t)
            u = min(a, p, l+r)
            assert max(l, r) <= u <= l+r
            casos['cota_menor'] += u < a
            casos['ganancia_por_signo'] += u < min(a, p)
            casos['cero'] += u == 0
            casos['con_saldo'] += u != 0
            if len(filas) == k:
                filas.append([0, 0, 0])
            filas[k][0] += u
            filas[k][1] += l
            filas[k][2] += r
            print(x, u, l, r, file=g)
    if extra:
        casos['solo_segunda'] += 1+sum(1 for _ in vn)
    print('Prefijos de 36 por caso', sorted(casos.items()))
    assert casos['cero']+casos['con_saldo'] == 433970 and len(filas) == 100590
    anterior = {(v['padre'], v['nivel']): v['abiertas'] for v in leer(op.previo)}
    saldos = []
    with (c/'ta').open() as f:
        for padre in GRUPO:
            total = [0]*15
            for u, l, r in filas:
                a = list(map(int, next(f).split()))
                assert len(a) == 45
                for i in range(15):
                    x, y, z = a[3*i:3*i+3]
                    assert 0 <= z <= min(x, y) <= x+y-z <= 3**i
                    total[i] += (x-z)*r+(y-z)*l+z*u
            for i, nuevo in enumerate(total):
                t, m = anterior[padre, i], 3**i << 373
                assert 0 < nuevo < t
                saldos.append((padre, i, t, nuevo, t-nuevo, m))
                if i in (0, 14):
                    print(padre, i, 'antes después diferencia por mil millones',
                          *(f'{Decimal(10**9*v)/m:.12f}' for v in (t, nuevo, t-nuevo)))
        assert not f.read()
    combinar(op.previo, saldos, op.salida, op.salida/'detalle')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for s in ('corte', 'primera', 'segunda', 'previo', 'salida'):
        p.add_argument('--'+s, type=Path, required=True)
    if not __debug__:
        p.error('Se necesitan las aserciones de control')
    calcular(p.parse_args())
