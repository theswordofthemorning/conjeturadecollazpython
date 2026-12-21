"""Codex B. Compara los cinco pesos 16 por prefijo y sustituye sólo esas 75 cifras."""
from argparse import ArgumentParser
from csv import DictReader,writer,reader
from decimal import Decimal,getcontext
from itertools import zip_longest
from pathlib import Path
from sys import path

getcontext().prec=45
padres=(65535,262143,327679,458751,524287)

def filas(p):
    with p.open() as f:
        for v in DictReader(f):
            yield {k:int(t) for k,t in v.items()}

def cuenta(op):
    path.insert(0,str(op.vecino.resolve()))
    from CodexBSaldo import por_grupo
    d=op.entradas
    grupos=por_grupo(d/'v300p',op.nueva,d/'clases34')
    anteriores={(v['padre'],v['b']):v['despues'] for v in filas(op.vecino/'CodexBSaldo300p.csv')}
    assert len(anteriores)==75
    e=op.evidencia
    assert all(v['padre'] not in padres for v in filas(e/'nuevas/saldo.csv'))
    original=list(filas(e/'casas/union.csv'))
    maxima=max(v['libre'] for v in filas(e/'ramas/13/ramasBinarias.csv') if v['binario']!=65535)
    assert len(original)==15
    restantes={}
    with (d/'ternA34').open() as f:
        for r in padres:
            previo=[0]*15
            nuevo=[0]*15
            for u,l,t,U,L,T in grupos:
                a=list(map(int,next(f).split()))
                assert len(a)==45
                for b in range(15):
                    x,y,z=a[3*b:3*b+3]
                    assert 0<=z<=min(x,y) and x+y-z<=3**b
                    previo[b]+=t*x+l*y-(l+t-u)*z
                    nuevo[b]+=(U-L)*x+(U-T)*y+(L+T-U)*(x+y-z)
            for b in range(15):
                assert previo[b]==anteriores[r,b]
                assert 0<nuevo[b]<=previo[b] and (not b or nuevo[b]<=nuevo[b-1]*3)
                restantes[r,b]=nuevo[b]
        assert not f.read()
    with op.saldo.open('w',newline='') as f:
        w=writer(f,lineterminator='\n')
        w.writerow(('padre','b','antes','despues','descuento','denominador'))
        for (r,b),n in restantes.items():
            a=anteriores[r,b]
            den=3**b<<373
            assert n*10**7>=den
            w.writerow((r,b,a,n,a-n,den))
    with op.union.open('w',newline='') as f:
        w=writer(f,lineterminator='\n')
        w.writerow(tuple(original[0]))
        for b,v in enumerate(original):
            den=3**b<<373
            m=max(restantes[r,b] for r in padres)
            peor=min(r for r in padres if restantes[r,b]==m)
            assert m>maxima*3**b and den==v['denominador']
            assert max(anteriores[r,b] for r in padres)==v['abiertas']
            recorte=sum(anteriores[r,b]-restantes[r,b] for r in padres)
            total=v['suma']-recorte
            base=(den-m)*10**14//den
            media=(6800*den-total)*10**14//(6800*den)
            assert base*den<(den-m)*10**14 and media*6800*den<(6800*den-total)*10**14
            w.writerow((b,peor,m,den,total,v['abiertas']-m,recorte,base,media,
                        sum(restantes[r,b]<anteriores[r,b] for r in padres),6800,v['superan']))
            print(b,peor,'piso',Decimal(base)/10**12,'media',Decimal(media)/10**12,
                  'abiertas por mil millones',f'{Decimal(m)*10**9/den:.12f}')
    for r in padres:
        print(r,'nivel 14, antes, ahora, ganancia por mil millones',
              *(f'{Decimal(t)*10**9/(3**14<<373):.12f}' for t in
                (anteriores[r,14],restantes[r,14],anteriores[r,14]-restantes[r,14])))

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for n in ('vecino','evidencia','entradas','nueva','saldo','union'):
        p.add_argument('--'+n,required=True,type=Path)
    if not __debug__:
        p.error('Se necesitan comprobaciones activas')
    cuenta(p.parse_args())
