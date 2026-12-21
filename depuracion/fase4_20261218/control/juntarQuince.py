"""Combinar las cifras tardías de B con las dos lecturas interiores de Astra."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from proyectarCasas import contar
from proyectarInterior import vectores
from saldoHorizonte import cambios
from inicioDesdeCero import leer, escribir
from saldoImpar import GRUPO, combinar, huella


def base(op):
    # Para el saldo anterior de los cinco sirven las 75 cuentas directas
    # de Codex B. Las nuevas diferencias se calcularán sobre esos saldos.
    antes = contar(op.anterior/'detalle')
    v = op.fuentes/'CodexBSaldo36.csv'
    assert huella(v) == next(s.split()[0] for s in
        (op.fuentes/'CodexBHuellas36.txt').read_text().splitlines() if s.endswith('  saldo.csv'))
    z = leer(v)
    assert len(z) == 75
    for f in z:
        r, b = f['padre'], f['nivel']
        assert r in GRUPO and 0 < f['despues'] < antes[r, b]
        antes[r, b] = f['despues']
    escribir(op.datos/'previo', 'padre nivel abiertas', [(r, b, a) for (r, b), a in sorted(antes.items())])


def cotejar_casas(op):
    a, b = op.anterior, op.datos/'inicial16'
    antes = contar(op.datos/'previo')
    final = contar(b/'detalle')
    ant, act = vectores(a), vectores(b)
    assert act.keys() <= ant.keys()
    grupos = {(r % 65536, r % 9): r for r, k in antes if k == 0}
    claves = dict(tuple(map(int, s.split())) for s in (a/'claves').read_text().splitlines())
    assert claves.keys() == ant.keys()
    n = max(claves.values())+1
    cambios = []
    for x, (d, l, r) in ant.items():
        u, v, w = act.get(x, (0, 0, 0))
        assert u <= d and v <= l and w <= r and v+w-u <= l+r-d
        assert max(v, w) <= u and v+w-u in (0, 2)
        if d != u or l != v or r != w:
            cambios.append((x % 65536, claves[x], d-u, l-v, r-w))
    print('De 14 a 15 en el tramo final', len(cambios), 'prefijos que ganan,',
          len(ant)-len(act), 'se agotan', flush=True)
    dif = Counter()
    for z, factor in ((a, -1), (b, 1)):
        for f in leer(z/'ajustes.csv'):
            dif[f['padre'], f['nivel']] += factor*f['descontar']
    with (a/'tb').open() as g:
        for padre in GRUPO:
            filas = [list(map(int, next(g).split())) for _ in range(n)]
            for h, indice, d, l, r in cambios:
                p = grupos[h, padre % 9]
                fila = filas[indice]
                for j in range(15):
                    x, y, z = fila[3*j:3*j+3]
                    dif[p, j] += r*(x-z)+l*(y-z)+d*z
        assert not g.read()
    assert len(antes) == 102000 and antes.keys() == final.keys()
    for v, z in antes.items():
        assert dif[v] == z-final[v] and (dif[v] == 0) == (v[0] in GRUPO)
    print('Concuerdan por diferencias los saldos de los 6795 y se mantienen los 75 de B', flush=True)


def ampliar(op):
    d = op.datos
    antes = contar(d/'inicial16/detalle')
    base = op.original
    firmas = dict(tuple(map(int, l.split())) for l in (base/'claves').read_text().splitlines())
    assert len(firmas) == 433970 and max(firmas.values()) == 100589
    niveles = [37, 44, 47]
    deltas = {}
    peticiones = []
    for j in niveles:
        a, ac = cambios(d/f'a{j}.saldo', j, False)
        b, bc = cambios(d/f'b{j}.saldo', j, True)
        assert a == b and a.keys() <= firmas.keys()
        del b
        for k in sorted(ac.keys() | bc.keys()):
            peticiones.append((j, k, ac[k], bc[k]))
        for x, (n, l, r) in a.items():
            t = deltas.setdefault(firmas[x], {i:[0, 0, 0] for i in niveles})[j]
            t[0] += n
            t[1] += l
            t[2] += r
        print('Hasta', j, 'ambos métodos en', len(a), 'prefijos', flush=True)
    escribir(d/'avisos.csv', 'hasta fecha sucesivos terminales', peticiones)
    saldos = {k:[] for k in niveles}
    with (base/'ta').open() as f, (base/'tb').open() as g:
        for padre in GRUPO:
            avances = {k:[0]*15 for k in niveles}
            for i in range(100590):
                u, v = next(f), next(g)
                if i not in deltas:
                    continue
                assert u == v
                fila = list(map(int, u.split()))
                for j in niveles:
                    n, l, r = deltas[i][j]
                    for b in range(15):
                        x, y, z = fila[3*b:3*b+3]
                        t = (x-z)*r+(y-z)*l+z*n
                        assert t == x*r+y*l-(l+r-n)*z and t >= 0
                        avances[j][b] += t
            for b in range(15):
                a = antes[padre, b]
                den = 3**b << 373
                m = 0
                for j in niveles:
                    t = avances[j][b]
                    assert m < t < a
                    m = t
                    saldos[j].append((padre, b, a, a-t, t, den))
                if b in (0, 14):
                    print(padre, b, 'resto a escala 10^21', (a-m)*10**21//den, flush=True)
        assert not f.read() and not g.read()
    for j in niveles:
        u = d/f'h{j}'
        u.mkdir(exist_ok=True)
        combinar(d/'inicial16/detalle', saldos[j], u, u/'detalle')
    final = contar(d/'h47/detalle')
    previo = contar(op.antes47/'detalle')
    assert final.keys() == previo.keys() and all(0 < n < previo[v] for v, n in final.items())
    nuevos = [(r, b, previo[r, b], a, 3**b << 373) for (r, b), a in final.items()
              if a*10**7 < 3**b << 373 <= previo[r, b]*10**7]
    escribir(d/'cruces.csv', 'padre b antes ahora total', nuevos)
    print('Cruces adicionales', [(r, b) for r, b, *_ in nuevos])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for a in ('anterior', 'datos', 'fuentes', 'original', 'antes47'):
        p.add_argument('--'+a, type=Path, required=True)
    p.add_argument('--modo', choices=('base', 'casas', 'ampliar'), required=True)
    op = p.parse_args()
    {'base': base, 'casas': cotejar_casas, 'ampliar': ampliar}[op.modo](op)
