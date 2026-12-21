"""Cuadrar por cada prefijo las retiradas nuevas hasta el impar 69."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from saldoImpar import GRUPO, combinar
from inicioDesdeCero import leer, escribir


def particion(fila):
    x, f, l, r = map(int, fila.split(','))
    a, b, c = f-l, f-r, l+r-f
    assert min(a,b,c) >= 0 and c in (0,2) and f <= 1 << 355
    return x,(a,b,c)


def comparar(op):
    clases = {int(x): int(y) for x,y in (s.split() for s in op.clases.read_text().splitlines())}
    assert len(clases)==112928
    n = 1+max(clases.values())
    assert n == 27054
    filas = [[0]*6 for _ in range(n)]
    cuenta = Counter()
    usados = set()
    with op.viejo.open() as a, op.nuevo.open() as b:
        assert next(a)==next(b)=='cabecera,libre,izquierda,derecha\n'
        for i, (v, w) in enumerate(zip(a,b,strict=True)):
            x, p = particion(v)
            y, q = particion(w)
            assert x == y == 65535+65536*i
            assert all(t >= s for t,s in zip(p,q))
            if not sum(p):
                continue
            usados.add(x)
            f = filas[clases[x]]
            for j,h in enumerate(p+q):
                f[j] += h
            cuenta[sum(q)>0, p!=q] += 1
    assert i+1 == 2**18 and usados == clases.keys()
    print('Prefijos según subsistencia y cambio', sorted(cuenta.items()))
    assert all(sum(f[:3]) > 0 for f in filas)
    for i in (0,3):
        print('Sólo 0, sólo 1, sin decidir',*[sum(f[i+k] for f in filas) for k in range(3)])
    saldos = []
    ajustes = []
    with op.columnas.open() as f:
        for r in GRUPO:
            a,b,c,s = ([0]*15 for _ in range(4))
            for v in filas:
                linea = tuple(map(int, next(f).split()))
                assert len(linea)==45
                for j in range(15):
                    x,y,z = linea[3*j:3*j+3]
                    assert 0<=z<=min(x,y) and x+y-z<=3**j
                    antes = v[0]*x + v[1]*y + v[2]*(x+y-z)
                    final = v[3]*x + v[4]*y + v[5]*(x+y-z)
                    assert antes>=final
                    a[j] += antes
                    b[j] += final
                    c[j] += int(final<antes)
                    s[j] += int(not final and antes>0)
            for j in range(15):
                saldos.append((r,j,a[j],b[j],a[j]-b[j],3**j<<373))
                ajustes.append((r,j,c[j],s[j]))
        assert not f.read()
    control = {(v['padre'],v['nivel']):tuple(v.values()) for v in leer(op.saldo)}
    assert all(control[r,j]==(r,j,*v) for r,j,*v in saldos)
    escribir(op.salida/'ajustes.csv','padre nivel cambian se_agotan',ajustes)
    combinar(op.datos,saldos,op.salida,op.detalle)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('clases','columnas','viejo','nuevo','saldo','datos','salida','detalle'):
        p.add_argument('--'+c,type=Path,required=True)
    comparar(p.parse_args())
