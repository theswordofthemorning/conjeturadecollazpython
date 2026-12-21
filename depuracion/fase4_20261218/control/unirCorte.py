"""Combinar los signos en la fecha de corte y contrastar las retiradas netas."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from cruceRamas import resumen


def contar(b, c):
    f, l, r = b
    x, y, z = c
    assert 0 <= z <= min(x, y)
    a = r*x+l*y-(r+l-f)*z
    t = f*z+(x-z)*r+(y-z)*l
    assert a == t and 0 <= r+l-f <= min(l, r)
    return a


def agrupar(op):
    con_clase = {int(x): int(v) for x, v in
                 (l.split() for l in op.clases.read_text(encoding='utf-8').splitlines())}
    usados = set()
    grupos = [[0]*3 for _ in range(max(con_clase.values())+1)]
    chequeo = Counter()
    with op.prefijos.open(encoding='utf-8') as f:
        for i, fila in enumerate(DictReader(f)):
            x, u, l, r = map(int, fila.values())
            assert x == 65535+65536*i and 0 <= max(l, r) <= u <= 2**(389-op.corte)
            if not u:
                continue
            assert min(r, l) >= 0 and l+r-u in (0, 2)
            clave = x % 2**op.corte
            usados.add(clave)
            chequeo[l+r-u] += 1
            c = grupos[con_clase[clave]]
            c[0] += u
            c[1] += l
            c[2] += r
    assert i+1 == 2**(op.corte-16) and usados == con_clase.keys()
    assert all(v[0] for v in grupos)
    print('Prefijos según solape', chequeo, 'ternas', len(grupos))
    return grupos


def aplicar(op):
    grupos = agrupar(op)
    e = op.evidencia
    previos = {(v['padre'], v['nivel']): v['abiertas'] for v in leer(op.previo)}
    for v in leer(e/'saldoIntervalo.csv'):
        previos[v['padre'], v['nivel']] -= v['descuento']
    assert len(previos) == 15*6800
    padres = sorted(r for r, b in previos if r % 65536 == 65535 and b == 0)
    assert len(padres) == 5
    antiguas = {(v['padre'], v['b']): v['union'] for v in leer(e/'derecha.csv')}
    nuevos = Counter()
    modificados = Counter()
    completas = Counter()
    d = sum(v[0] for v in grupos)
    with op.columnas.open(encoding='utf-8') as f:
        for r in padres:
            for u in grupos:
                linea = tuple(map(int, next(f).split()))
                assert len(linea) == 45
                anterior = None
                for b in range(15):
                    a = contar(u, linea[3*b:3*b+3])
                    c = u[0]*(3**b-antiguas[r, b])
                    assert a <= c and (anterior is None or a <= 3*anterior)
                    anterior = a
                    nuevos[r, b] += a
                    modificados[r, b] += int(a < c)
                    completas[r, b] += int(a == 0)
            for b in range(15):
                assert d*(3**b-antiguas[r, b]) == previos[r, b]
        assert not f.read()
    res = []
    antes = leer(e/'unionIntervalo.csv')
    saldo = []
    detalle = []
    for b in range(15):
        p = {r: v for (r, k), v in previos.items() if k == b}
        q = {r: nuevos.get((r, b), u) for r, u in p.items()}
        for r in padres:
            saldo.append((r, b, p[r], q[r], p[r]-q[r], modificados[r, b], completas[r, b]))
        assert max(p.values()) == antes[b]['abiertas'] and sum(p.values()) == antes[b]['suma']
        v = resumen(b, q, p)
        assert v[9] == 5 and v[-1] == 6800
        res.append(v)
        detalle.extend((r, b, q[r]) for r in sorted(q))
        if b in (0, 14):
            print('Nivel', b, 'peor', v[1], 'cobertura', v[7], 'media', v[8],
                  'superan el umbral', sum(a*10**7 < v[3] for a in q.values()))
    escribir(op.salida/'corte.csv', 'padre nivel antes despues descuento grupos_mejores grupos_vacios', saldo)
    escribir(op.salida/'union.csv', ' '.join(antes[0]), res)
    escribir(op.detalle, 'padre nivel abiertas', detalle)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('evidencia', 'clases', 'prefijos', 'columnas', 'previo', 'salida', 'detalle'):
        p.add_argument('--'+campo, type=Path, required=True)
    p.add_argument('--corte', type=int, required=True)
    aplicar(p.parse_args())
