"""Comprobar la ganancia proyectando de J a 16 sin agrupar las ternas."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir

PILOTO = 9426031


def signo(a, j):
    for n in range(j):
        if n >= 16 and a % 3 == 1:
            return a & 1
        a = (3*a+1 if a & 1 else a)//2
    return 2


def contar(ruta):
    return {(v['padre'], v['nivel']): v['abiertas'] for v in leer(ruta)}


def prefijos(d):
    with (d/'prefijos').open() as f:
        for linea in f:
            a, n, l, r = map(int, linea.split())
            yield a, (n-l, n-r, l+r-n)


def verificar(op):
    antes = contar(op.previo)
    despues = contar(op.datos/'detalle')
    assert len(antes) == len(despues) == 102000
    inicial = dict(prefijos(op.base))
    total = defaultdict(lambda: [0, 0, 0])
    columnas = {}
    for c in leer(op.columnas):
        if c['fijos'] or c['padre'] % 65536 == 65535:
            continue
        a, b, d = c['libre'], c['izquierda'], c['derecha']
        columnas[c['padre'], c['nivel']] = (a+d, a+b, a+b+d)
    assert len(columnas) == 6795*15

    j = op.fecha
    grupos = {(r % 65536, r % 9): r for r, b in antes if not b}
    claves = [tuple(map(int, linea.split())) for linea in (op.datos/'claves').read_text().splitlines()]
    n = max(i for a, i in claves)+1
    ramas = []
    for (a, cantidades), (x, k) in zip(prefijos(op.datos), claves, strict=True):
        assert a == x and min(cantidades) >= 0
        h, s = x % 65536, signo(a, j)
        elevadas = total[h]
        for i in range(3):
            elevadas[i if s == 2 else s] += cantidades[i]
        ramas.append((a, h, s, k, cantidades))
    assert {h: tuple(c) for h, c in total.items()} == inicial
    ganancias = Counter()
    ejemplo = []
    with (op.datos/'tb').open() as f:
        for padre in sorted(r for r, b in antes if b == 0 and r % 65536 == 65535):
            bloque = [list(map(int, next(f).split())) for _ in range(n)]
            for a, h, s, k, (izq, der, dos) in ramas:
                r = grupos[h, padre % 9]
                fila = bloque[k]
                for b in range(15):
                    l, u, ambos = fila[3*b:3*b+3]
                    libre = l+u-ambos
                    p, q, todo = columnas[r, b]
                    if s != 2:
                        p = q = todo = p if s == 0 else q
                    assert 0 <= l <= p and 0 <= u <= q and max(l, u) <= libre <= todo
                    delta = izq*(p-l)+der*(q-u)+dos*(todo-libre)
                    ganancias[r, b] += delta
                    if j == 23 and a == PILOTO % 2**23:
                        assert s == 1 and h == 54383
                        if r == 578671:
                            assert l == u == 0 and delta == (izq+der+dos)*p > 0
                        ejemplo.append((r, b, a, izq+der+dos, p, l, u, ambos, delta))
        assert not f.readline()
    ajustes = Counter()
    for d, factor in ((op.base, 1), (op.datos, -1)):
        for v in leer(d/'ajustes.csv'):
            ajustes[v['padre'], v['nivel']] += factor*v['descontar']
    solapes = []
    for k, valor in antes.items():
        assert 0 <= ajustes[k] <= ganancias[k]
        assert valor-despues[k] == ganancias[k]-ajustes[k]
        if ajustes[k]:
            solapes.append((*k, ganancias[k], ajustes[k], valor-despues[k]))
    if j == 23:
        assert len(ejemplo) == 75
        escribir(op.datos/'piloto.csv', 'padre b prefijo total antes cl cr clr ganadas', sorted(ejemplo))
    escribir(op.datos/'solapes.csv', 'padre b ganadas repetidas netas', sorted(solapes))
    print(len(ramas), 'ramas proyectan en', len(total), 'cabeceras.', len(solapes),
          'ajustes netos. Concordancia por diferencias en', len(antes), 'saldos.')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for k in ('base', 'datos', 'columnas', 'previo'):
        p.add_argument('--'+k, type=Path, required=True)
    p.add_argument('--fecha', type=int, required=True)
    verificar(p.parse_args())
