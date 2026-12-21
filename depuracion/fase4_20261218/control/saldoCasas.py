"""Cuenta por fecha, prefijo, firma y primer signo posterior al prefijo."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from intervaloVisita import visita, salto
from cruceRamas import resumen

PADRES = [65535, 262143, 327679, 458751, 524287]


def invertir(y, p, j, x, v):
    # Se detiene en el primer precio inferior a uno o empate con orden.
    # Otra ruta por la pendiente exacta, con v como peso efectivo inicial.
    def comprobar(z, d, i):
        num = 3**v << d
        den = 3**i << j
        if num < den or num == den and z < x:
            assert z < x
            return True
        if z % 3 == 0 or i == v+p:
            return False
        if (3**v << (d+v+p-i)) > 3**(v+p) << j:
            return False
        return (z % 3 == 2 and comprobar((2*z-1)//3, d+1, i+1)) or comprobar(z*2, d+1, i)
    return comprobar(y, 0, 0)


def restringida(r, n, t, a, b, j):
    control = [0, 0, 0]
    m = 3**(b+2)
    for s in range(t, 3**b, 3**n):
        # Resolver ambos módulos y elevar a un representante de orden seguro.
        i = ((r+589824*s-a)*pow(2**j, -1, m)) % m
        x = a+(i << j)
        if x < 2**30:
            x += m << j
        assert x >= 2**30 and (x-r-589824*s) % m == 0
        z, w = salto(x, j)
        fila = []
        for y, v in [(z, w), (z//3, w-1), (3*z+z % 3, w+1)]:
            hay = visita(x, y, v+b+2)
            if hay:
                p, d, u = hay
                assert u < x and 3**v << d <= 3**p << j
            assert bool(hay) == invertir(y, b+2, j, x, v)
            fila.append(bool(hay))
        d, l, dr = fila
        control[0] += not (d or l)
        control[1] += not (d or dr)
        control[2] += not (d or l or dr)
    return control


def producto(total, l, r, cl, cr, clr):
    assert 0 <= clr <= min(cl, cr) and max(l, r) <= total <= l+r
    a = r*cl+l*cr-(l+r-total)*clr
    assert a == (total-l)*cl+(total-r)*cr+(l+r-total)*(cl+cr-clr)
    return a


def contar(op):
    j = op.fecha
    d = op.datos
    base = {(f['padre'], f['nivel']): f['abiertas'] for f in leer(op.previo)}
    grupos = {(r % 65536, r % 9): r for r, b in base if b == 0}
    assert len(grupos) == 6800
    por_firma = defaultdict(Counter)
    clave_de = {}
    with (d/'claves').open() as f, (d/'prefijos').open() as g:
        for k, l in zip(f, g, strict=True):
            a, n = map(int, k.split())
            x, total, iz, dr = map(int, l.split())
            assert x == a and a not in clave_de
            clave_de[a] = n
            anterior = por_firma[n].get(a % 65536, (0, 0, 0))
            por_firma[n][a % 65536] = (anterior[0]+total, anterior[1]+iz, anterior[2]+dr)
    abiertas = Counter()
    nm = len(por_firma)
    with op.ternaria.open() as f:
        for padre in PADRES:
            for numero in range(nm):
                a = list(map(int, next(f).split()))
                assert len(a) == 45
                for h, (total, l, dr) in por_firma[numero].items():
                    r = grupos[h, padre % 9]
                    for b in range(15):
                        abiertas[r, b] += producto(total, l, dr, *a[3*b:3*b+3])
        assert not f.readline()
    ajustes = []
    for v in leer(d/'mixtas.csv'):
        r, n, t, _, x, a, total, l, dr = v.values()
        assert x % 2**j == a
        if a not in clave_de:
            continue
        for b in range(n, 15):
            col = restringida(r, n, t, a, b, j)
            valor = producto(total, l, dr, *col)
            abiertas[r, b] -= valor
            ajustes.append((r, n, t, a, b, *col, valor))
    for (r, b), n in base.items():
        if r % 65536 == 65535:
            abiertas[r, b] = n
    assert set(abiertas) == set(base)
    diferencias = [(r, b, n, abiertas[r, b]) for (r, b), n in base.items()
                   if abiertas[r, b] > n or (j == 16 and op.tritos == 13 and abiertas[r, b] != n)]
    if diferencias:
        raise ValueError((len(diferencias), diferencias[:2]))
    destino = op.salida
    escribir(destino/'ajustes.csv', 'padre n t prefijo nivel cl cr clr descontar', ajustes)
    escribir(destino/'detalle', 'padre nivel abiertas', [(r, b, abiertas[r, b]) for r, b in sorted(base)])
    finales = []
    for b in range(15):
        previas = {r: n for (r, k), n in base.items() if k == b}
        actuales = {r: abiertas[r, b] for r in previas}
        superan = sum(v*10**7 < 2**373*3**b for v in actuales.values())
        f = resumen(b, actuales, previas)
        finales.append((*f, superan))
        if b in (0, 14):
            print('Corte', j, 'nivel', b, 'ganan', f[9], 'superan', superan, 'media', f[8],
                  'ganancia 578671', previas[578671]-actuales[578671])
    campos = ('cifras peor abiertas denominador suma ganadas_peor ganadas_total '
              'cobertura_x10a12 media_x10a12 padres_con_ganancia padres_con_resto superan')
    escribir(destino/'union.csv', campos, finales)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('datos', 'ternaria', 'previo', 'salida'):
        p.add_argument('--'+c, type=Path, required=True)
    p.add_argument('--fecha', type=int, required=True)
    p.add_argument('--tritos', type=int, choices=(13, 14, 15), default=13)
    contar(p.parse_args())
