"""Reducir los 530 cierres de sucesores al primer encuentro de las rutas."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir, camino
from repartirRamas import Profunda
from saldoRacha import fecha_signo


def reducir(x, y, d):
    xs, ws = camino(x,389)
    ys, ps = camino(y,d)
    j = 389
    assert 0 < y < x and xs[j] == ys[d]
    while j and d and xs[j-1] == ys[d-1]:
        j -= 1
        d -= 1
    delta = ps[d]-ws[j]
    a = 3**max(0,delta) << max(0,16-j)
    b = 3**max(0,-delta) << max(0,16-j)
    q, u = divmod(x, a << j)
    v = y-q*(b << d)
    assert 0 < v < u and b << d <= a << j
    return j,d,u,v,a,b


def obtener(op):
    e = op.evidencia
    q = Profunda(op)
    pares = {int(l.split()[0]) for l in op.pares.read_text().splitlines()}
    modos = {v['binario']:v['modo'] for v in leer(e/'avisos.csv')}
    casos = Counter()
    directas, familias, claves, descartar = [],[],set(),[]
    ruta = e/'siguientes/arboles.csv'
    for f in leer(ruta):
        r,t,n,b = (f[k] for k in ('padre','t','nodo','minimo'))
        if n != 1 or b>14:
            continue
        x = r+589824*t
        m = modos[x%65536]
        assert x%65536 != 65535
        if f['pD']>=0 and f['pD']<=f['peso']+2+b:
            j,d,u,v,a,h = reducir(x, f['yD'], f['dD'])
            assert max(0,f['pD']-f['peso']-2) == b
            directas.append((r,t,b,j,d,u,v,a,h))
            if j>=34 and x%2**34 in pares:
                casos['pareja']+=1
                continue
            q.pedidos.clear()
            q.prefijo(x,max(16,j),m)
            if not q.pedidos:
                casos['prefijo']+=1
                continue
            if j<=16:
                casos['entrada']+=1
                continue
            if b:
                assert j==17 and r==360447
                casos['columna']+=1
                continue
            assert a==1 and v<u
            casos['D']+=1
            tipo = 0
        else:
            j,d,u = 389,-1,x
            assert not b and f['dL']>=0 and f['dR']>=0
            casos['LR']+=1
            tipo = 1
            q.pedidos.clear()
            q.prefijo(x,j,m)
        i,s = fecha_signo(camino(x,j)[0],16)
        assert 16<=i<j and u==x%2**j
        assert all((u-v[5])%2**min(j,v[3]) for v in familias)
        clave = next(iter(q.pedidos), (j,0,0,0))
        assert len(q.pedidos)<=1
        claves.update(q.pedidos)
        familias.append((r,t,tipo,j,d,u,i,s,*clave[1:]))
        if j<34:
            for z in sorted(p for p in pares if p%2**j==u):
                q.pedidos.clear()
                q.prefijo(z,34,m)
                if q.pedidos:
                    c,=q.pedidos
                    claves.add(c)
                    descartar.append((r,t,z,*c[1:]))
    print('Primer encuentro y controles',dict(casos))
    assert len(directas)==527 and len(familias)==90
    print('Exclusiones a 34 tras el prefijo',len(descartar))
    escribir(op.salida/'directas.csv','padre t nivel j d origen socio a h',directas)
    escribir(op.salida/'familias.csv','padre t tipo j d origen i signo peso z f',familias)
    escribir(op.salida/'exclusiones.csv','padre t pareja peso z f',descartar)
    for nombre,alto in [('largas',True),('cortas',False)]:
        with (op.salida/nombre).open('w') as f:
            for c in sorted(claves,reverse=True):
                if (c[0]>68)==alto:
                    print(*c,file=f)


if __name__ == '__main__':
    p=ArgumentParser(description=__doc__)
    for c in ('evidencia','pares','inversas','salida'):
        p.add_argument('--'+c,type=Path,required=True)
    p.set_defaults(tritos=13,respuestas=None)
    obtener(p.parse_args())
