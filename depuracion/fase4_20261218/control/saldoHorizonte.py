"""Conciliar los avisos sucesivos con la comparación terminal por prefijo."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from saldoImpar import combinar, GRUPO

MOD = 2**36


def cambios(f, fecha, extremo):
    v = {}
    signos = Counter()
    with f.open() as g:
        for linea in g:
            n, x, d, l, r = map(int, linea.split())
            assert 37 <= abs(n) <= 49 and (n < 0 or n <= fecha)
            assert x % 65536 == 65535 and x < 1 << abs(n)
            if extremo:
                assert n == fecha or n < -fecha
            assert 0 <= min(d, l, r) <= max(d, l, r) <= 1 << (389-abs(n))
            assert d+l+r
            k = x % MOD
            a, b, c = v.get(k, (0, 0, 0))
            if n > 0:
                v[k] = a+d, b+l, c+r
            else:
                v[k] = a-d, b-l, c-r
            signos[n] += 1
    assert all(min(t) >= 0 for t in v.values())
    return {k:t for k,t in v.items() if any(t)}, signos


def unir(op):
    u = op.fecha
    uno, sa = cambios(op.uno, u, False)
    dos, sb = cambios(op.dos, u, True)
    assert uno == dos
    del dos
    registros = [(n, sa[n], sb[n]) for n in sorted(sa.keys() | sb.keys())]
    escribir(op.salida/'avisos.csv', 'fecha sucesivos terminales', registros)
    print('Hasta', u, 'coinciden en las ganancias de', len(uno), 'prefijos', flush=True)
    sumas = []
    n = agotados = movidos = 0
    t = op.original
    with (t/'prefijos').open() as f, (t/'claves').open() as g, (op.salida/'prefijos').open('w') as h:
        for p, q in zip(f, g, strict=True):
            x, d, l, r = map(int, p.split())
            y, k = map(int, q.split())
            assert x == y and d >= max(l, r) and min(l, r) >= 0
            assert l+r-d in (0, 2)
            a, b, c = uno.pop(x, (0, 0, 0))
            i, j, m = d-a, l-b, r-c
            assert i >= max(j, m) and min(j, m) >= 0 and j+m-i in (0, 2)
            movidos += j+m-i != l+r-d
            agotados += i == 0
            if k == len(sumas):
                sumas.append([0]*6)
            for indice, delta in enumerate((i, j, m, a, b, c)):
                sumas[k][indice] += delta
            print(x, i, j, m, file=h)
            n += 1
    assert n == 433970 and len(sumas) == 100590 and not uno
    print('Agotados', agotados, 'pierden la opción doble', movidos, flush=True)
    antes = {(v['padre'], v['nivel']): v['abiertas'] for v in leer(op.previo)}
    saldo = []
    with (t/'ta').open() as f, (t/'tb').open() as g:
        for padre in GRUPO:
            total = [0]*15
            ganan = [0]*15
            for i, j, m, a, b, c in sumas:
                s = next(f)
                assert next(g) == s
                fila = list(map(int, s.split()))
                assert len(fila) == 45
                for nivel in range(15):
                    cl, cr, dos = fila[3*nivel:3*nivel+3]
                    assert 0 <= dos <= min(cl, cr) <= max(cl, cr) <= cl+cr-dos <= 3**nivel
                    total[nivel] += (i-j)*cl+(i-m)*cr+(j+m-i)*(cl+cr-dos)
                    ganan[nivel] += c*(cl-dos)+b*(cr-dos)+a*dos
            for nivel, (t, delta) in enumerate(zip(total, ganan, strict=True)):
                z = antes[padre, nivel]
                den = 3**nivel << 373
                assert z == t+delta and 0 < t < z
                saldo.append((padre, nivel, z, t, delta, den))
                if nivel in (0, 14):
                    print(padre, nivel, 'resto, avance x10^21', t*10**21//den, delta*10**21//den, flush=True)
        assert not f.read() and not g.read()
    combinar(op.previo, saldo, op.salida, op.salida/'detalle')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for nombre in ('previo', 'original', 'uno', 'dos', 'salida'):
        p.add_argument('--'+nombre, type=Path, required=True)
    p.add_argument('--fecha', type=int, required=True)
    unir(p.parse_args())
