"""Codex B. Diferencias por signo para los cinco padres de peso 16."""
from pathlib import Path
from argparse import ArgumentParser
from csv import DictReader,writer,reader
from collections import defaultdict
from decimal import Decimal,getcontext
getcontext().prec=42

def saldos(op):
    clave={int(x):int(k) for x,k in (l.split() for l in op.clases.read_text().splitlines())}
    n=max(clave.values())+1
    cambios=defaultdict(lambda:[0,0,0])
    prec=0
    with op.antes.open() as a,op.despues.open() as d:
        if op.fecha==34:
            a,d=reader(a),reader(d)
            assert next(a)==next(d)
        else:
            a,d=(l.split() for l in a),(l.split() for l in d)
        for f,g in zip(a,d,strict=True):
            x,u,l,r=map(int,f)
            y,U,L,R=map(int,g)
            assert x==y
            assert max(l,r)<=u<=l+r and max(L,R)<=U<=L+R
            assert 0<=L<=l and 0<=R<=r and 0<=U<=u
            if u:
                assert x in clave
                prec+=1
            if u!=U or l!=L or r!=R:
                assert (U,L,R) in ((l,l,0),(r,0,r),(0,0,0))
                t=cambios[clave[x]]
                t[0]+=u-U
                t[1]+=l-L
                t[2]+=r-R
    assert prec==len(clave)
    print('Grupos que cambian',len(cambios),'de',n)
    base={(int(a['padre']),int(a['b'])):int(a['despues']) for a in DictReader(op.cinco.open())}
    with op.columnas.open() as c,op.salida.open('w',newline='') as s:
        o=writer(s,lineterminator='\n')
        o.writerow('padre b antes despues descuento denominador'.split())
        for padre in sorted({r for r,_ in base}):
            rebajas=[0]*15
            for i in range(n):
                linea=next(c)
                if i not in cambios:
                    continue
                v=list(map(int,linea.split()))
                assert len(v)==45
                u,l,r=cambios[i]
                for b in range(15):
                    x,y,z=v[3*b:3*b+3]
                    assert 0<=z<=min(x,y)
                    a=u*z+r*(x-z)+l*(y-z)
                    assert a==x*r+y*l-(l+r-u)*z and a>=0
                    rebajas[b]+=a
            for b,v in enumerate(rebajas):
                a=base[padre,b]
                t=a-v
                den=3**b<<373
                assert 0<t<=den and (b==0 or t<=3*anterior)
                anterior=t
                o.writerow((padre,b,a,t,v,den))
                if b in (0,14):
                    print(padre,b,'antes, ahora, descuenta',
                          *(f'{Decimal(n)*10**9/den:.12f}' for n in (a,t,v)))
        assert not c.read()
if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for n in ('antes','despues','clases','columnas','cinco','salida'):
        p.add_argument('--'+n,type=Path,required=True)
    p.add_argument('--fecha',type=int,required=True)
    if not __debug__:
        p.error("Se necesitan comprobaciones activas")
    saldos(p.parse_args())
