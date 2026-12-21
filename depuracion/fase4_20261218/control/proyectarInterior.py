"""Valorar la pérdida de opciones en las columnas del corte anterior en 23."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proyectarCasas import contar, prefijos
from inicioDesdeCero import leer, escribir
from saldoImpar import GRUPO, huella


def vectores(d):
    return {a: (i+j+c, j+c, i+c) for a, (i, j, c) in prefijos(d)}


def comparar(op):
    base = contar(op.previo)
    previo = vectores(op.base)
    antes = base
    cambios = []
    resumen = []
    filas = [antes]
    for k, d in enumerate((op.uno, op.dos), 15):
        desp = contar(d/'detalle')
        nuevo = vectores(d)
        assert desp.keys() == base.keys() and len(desp) == 102000
        assert nuevo.keys() <= previo.keys()
        for f in ('mixtas.csv', 'ajustes.csv'):
            assert huella(op.base/f) == huella(d/f)
        dif = {}
        for x, (u, v, w) in previo.items():
            a, b, c = nuevo.get(x, (0, 0, 0))
            assert a >= max(b, c) and min(b, c) >= 0 and b+c-a in (0, 2)
            assert u >= a and v >= b and w >= c and v+w-u >= b+c-a
            if (u, v, w) != (a, b, c):
                dif[x] = (u-a, v-b, w-c)
        cambios.append(dif)
        filas.append(desp)
        print('Precisión', k, 'prefijos que cambian', len(dif), 'agotados', len(previo)-len(nuevo),
              'dobles que cambian', sum(a < b+c for a, b, c in dif.values()), flush=True)
        previo = nuevo
    grupos = {(r % 65536, r % 9): r for r, b in base if b == 0}
    claves = dict(tuple(map(int, s.split())) for s in (op.base/'claves').read_text().splitlines())
    n = max(claves.values())+1
    assert all(d.keys() <= claves.keys() for d in cambios)
    ganancias = [Counter(), Counter()]
    with (op.base/'tb').open() as g:
        for p in GRUPO:
            columnas = [list(map(int, next(g).split())) for _ in range(n)]
            for cant, dif in zip(ganancias, cambios, strict=True):
                for x, (d, l, r) in dif.items():
                    fila = columnas[claves[x]]
                    padre = grupos[x % 65536, p % 9]
                    for b in range(15):
                        cl, cr, ambas = fila[3*b:3*b+3]
                        assert 0 <= ambas <= min(cl, cr) <= max(cl, cr) <= cl+cr-ambas <= 3**b
                        cant[padre, b] += r*(cl-ambas)+l*(cr-ambas)+d*ambas
        assert not g.read()
    avisos = {}
    for s in op.diez.read_text().splitlines():
        h, w, m, q, a, l, z = map(int, s.split())
        assert a == l > 0 and z == 0 and w >= 14 and m in (1, 3) and 0 < q <= 2**18
        avisos[h] = a
    assert len(avisos) == 10 and 65535 not in avisos
    columnas = {(v['padre'], v['nivel']): v['libre']+v['izquierda']
                for v in leer(op.columnas) if not v['fijos'] and v['padre'] % 65536 in avisos}
    assert len(columnas) == 750
    testigos = []
    cruces = []
    for b in range(15):
        N = 3**b << 373
        padres = [r for r, t in base if t == b]
        ganan = [0, 0]
        total = [0, 0]
        superan = [0, 0, 0]
        adelantan = [0, 0, 0]
        for r in padres:
            v = r, b
            a, t, z = [f[v] for f in filas]
            assert 0 < z <= t <= a <= N
            assert (t == a) == (r in GRUPO)
            for i, delta in enumerate((a-t, t-z)):
                assert ganancias[i][v] == delta
                total[i] += delta
                ganan[i] += delta > 0
            for i, f in enumerate(filas):
                superan[i] += f[v]*10**7 < N
            if v in columnas:
                anterior = avisos[r % 65536]*columnas[v]
                testigos.append((r, b, columnas[v], avisos[r % 65536], a, anterior, t, z))
                adelantan[0] += anterior < a
                adelantan[1] += t < anterior
                adelantan[2] += z < anterior
            if z*10**7 < N <= a*10**7:
                cruces.append((r, b, a, t, z, N))
        resumen.append((b, *ganan, *total, *superan, *adelantan))
        if b in (0, 14):
            print('Nivel', b, 'mejoran', ganan, 'superan', superan, 'en los 50', adelantan)
    print('Cruces', [(r, b) for r, b, *_ in cruces])
    escribir(op.salida/'cruces.csv', 'padre b antes inicial15 inicial16 total', sorted(cruces))
    escribir(op.salida/'balance.csv',
             'b ganan15 ganan16 neto15 neto16 superanAntes superan15 superan16 mejoraB sobreB15 sobreB16', resumen)
    escribir(op.salida/'avisos.csv',
             'padre b columnas16 binarias antes productoB corte23inicial15 corte23inicial16', sorted(testigos))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for a in ('previo', 'base', 'uno', 'dos', 'columnas', 'diez', 'salida'):
        p.add_argument('--'+a, type=Path, required=True)
    comparar(p.parse_args())
