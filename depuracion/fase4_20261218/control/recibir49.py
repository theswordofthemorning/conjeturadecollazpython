"""Contrastar resúmenes de Codex B con F4-331 y conservar el alcance de cada cifra."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from proyectarCasas import contar
from saldoImpar import GRUPO, huella


def recibo(p, indice, linea):
    registros = [j.split() for j in (p.parent/indice).read_text().splitlines()]
    assert [l[0] for l in registros if len(l) == 2 and l[1] == linea] == [huella(p)]
    print(huella(p), '', p.parent.name+'/'+p.name)
    return leer(p)


def contrastar(op):
    p = op.fuentes/'CodexBPlena'
    q = op.fuentes/'CodexB49'
    i = op.fuentes/'CodexBIntermedia'
    f = recibo(i/'CodexBSaldoIntermedia.csv', 'CodexBHuellas.txt', 'mixta/saldo.csv')
    g = recibo(q/'CodexBSaldo49.csv', 'CodexBHuellas49.txt', 'finalB/saldo.csv')
    u = recibo(q/'CodexBUnion49.csv', 'CodexBHuellas49.txt', 'finalB/union.csv')
    m, c, h = [recibo(p/('CodexB'+s+'.csv'), 'CodexBHuellas.txt', 'J23/'+s.lower()+'.csv')
               for s in ('Medidas', 'Cruces', 'Cercanos')]
    detalle = contar(op.mixta/'detalle')
    local = leer(op.mixta/'union.csv')
    assert len(f) == len(g) == 75 and len(u) == len(local) == len(m) == 15
    assert len(c) == 4 and len(h) == 21 and len(detalle) == 102000
    previos = {(v['padre'], v['nivel']): v['despues'] for v in f}
    for v in g:
        r, b = v['padre'], v['nivel']
        assert r in GRUPO and 0 < v['despues'] == detalle[r, b] < v['antes'] == previos[r, b]
    ajustes = []
    for v in [*c, *h]:
        r, b = v['padre'], v.get('nivel', 14)
        n = 3**b << 373
        a = detalle[r, b]
        valor = v.get('despues', v.get('abiertas'))
        assert r not in GRUPO and v['denominador'] == n
        if b == 14:
            assert 100*n < valor*10**9 < 120*n and r % 65536 == v['cabecera']
        else:
            assert v['antes'] > a > valor and valor*10**7 < n <= v['antes']*10**7
        ajustes.append((r, b, a, valor, min(a, valor)))
        detalle[r, b] = min(a, valor)
    escribir(op.mixta/'ajustes.csv', 'padre nivel local recibida minimo', ajustes)
    datos = []
    for b, (v, w, l) in enumerate(zip(u, m, local)):
        n = 3**b << 373
        assert n == v['denominador'] and b == v['nivel'] == w['nivel'] == l['nivel']
        a, s = v['abiertas'], v['suma']
        assert 0 < a == l['abiertas'] <= s <= 6800*a and v['peor'] == l['peor'] == w['peor']
        assert v['cobertura'] == (n-a)*10**14//n > w['cobertura_x10a12']
        assert v['media'] == (6800*n-s)*10**14//(6800*n) >= w['media_x10a12']
        assert v['superan'] == w['superan']
        if b:
            for r, t in list(detalle):
                if t == b:
                    detalle[r, b] = min(detalle[r, b], 3*detalle[r, b-1])
        grupo = [j for (r, t), j in detalle.items() if t == b]
        assert len(grupo) == 6800 and max(grupo) == a
        assert sum(j*10**7 < n for j in grupo) == v['superan']
        assert sum(grupo) >= s
        datos.append((b, v['peor'], n, a, sum(grupo), s, v['cobertura'], v['media'], v['superan']))
    escribir(op.mixta/'balance.csv',
             'nivel peor denominador maximo suma_con_ajustes suma_B piso media_B superan', datos)
    escribir(op.mixta/'parcial', 'padre nivel abiertas',
             [(r, b, v) for (r, b), v in sorted(detalle.items())])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--fuentes', type=Path, required=True)
    p.add_argument('--mixta', type=Path, required=True)
    contrastar(p.parse_args())
