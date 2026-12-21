"""Contraste de las pérdidas condicionadas por restos módulo 9 y de las ventanas."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
from math import comb
from csv import DictReader
from argparse import ArgumentParser


def otra(q,D,L):
    # Las dos primeras inversiones impares fijan el destino módulo nueve.
    # Para q=0, la primera inversión en t=1 ya es un cruce.
    pares=[]
    for j in range(2,L+1):
        for i in range(1+int(q==0),j):
            pares.append((j,(pow(2,-i,9)+3*pow(2,-j,9))%9))
    tabla=Counter(pares)
    bloque=[]
    largas=[F() for _ in range(9)]
    cortas=int(q==0)
    for p in range(2,L+1):
        t=(3**p).bit_length()-1-q
        if t>L:break
        if t<p:continue
        lib=[0]*9
        for j in ([t] if p==2 else range(2,t-p+3)):
            v=1 if p==2 else comb(t-j-1,p-3)
            for r in range(9):lib[r]+=v*tabla[j,r]
        for d,s,a in bloque:
            v=comb(t-s-1,p-d-1)
            for r in range(9): lib[r]-=v*a[r]
        assert min(lib)>=0
        bloque.append((p,t,lib))
        if p<=D:
            cortas+=sum(lib)
        else:
            for r in range(9):largas[r]+=F(lib[r],3**p)
    # Masa de las prolongaciones de la segunda impar, menos las que ya cruzaron.
    masa=[0]*9
    for (j,r),n in tabla.items():masa[r]+=n*9*4**(L-j)
    for p,t,a in bloque:
        for r in range(9):masa[r]-=a[r]*3**p*4**(L-t)
    assert min(masa)>=0
    sueltas=1+3*(L-int(q==0))
    for r in range(9):
        largas[r]+=F(masa[r]+sueltas,4**(L+q))
    return cortas,largas


def ventana(i,b,controles=False):
    h=i.bit_length()
    K=20*(i+h+52+2*b)
    u=12*i+13*h+672+26*b
    X=2*(K+4)*(1<<i)*3**u
    M=(1<<i)*3**u
    assert i<=K and 2**K<M and (K+1)*M<=X and 2**K*K<X
    assert X%(8*M)==0
    assert F(432*(K-i+1)*3**b,2**(h+52+2*b))<F(1,10**10)
    if controles:print('i',i,'b',b,'K',K,'u',u,'factor',2*(K+4),'bits de X',X.bit_length())


def prueba(op):
    Q,D,L=16,16,290
    assert 18*(1<<Q)*24**294<17*25**294
    assert 432*110*10**10<2**52 and 3**672>2**1040
    assert 3**6309<2**10000 and 2**500*27**10000*10**6309<20**10000*17**6309
    assert 3**12>2**19 and 3**13>2**20
    assert 4*2048**22<2187**22
    for b in (0,1,2,14,30,120):
        for i in (242,253,385,396,407,781,1727):ventana(i,b,i==396 and b in (0,14))
    lista=Counter()
    for x in op.datos.read_text().splitlines():
        q,c,h=map(int,x.split())
        lista[q,c%9]+=1
    with (op.salida/'capas.csv').open() as f:
        filas=list(DictReader(f))
    perdidas=[F(9,2**Q) for a in range(9)]
    for q in range(Q+1):
        n,v=otra(q,D,L)
        assert n==int(filas[q]['primeras'])
        assert sum(lista[q,c] for c in range(9))==int(filas[q]['b_impares'])
        for a in range(9):
            for r in range(9):
                perdidas[a]+=9*lista[q,((a+17)*(1<<q)-r)%9]*v[r]
    tabla=(op.salida/'vetos').read_bytes()
    with (op.salida/'cotas.csv').open() as f:
        for x in DictReader(f):
            r,a,m,t,lo,hi,b14=map(int,x.values())
            assert r%9==a and r%65536==65519 and t==3**14 and m==sum(tabla[(a+17)%9::9])
            alto=1-F(m,t)
            bajo=alto-perdidas[a]-F(1,10**10)
            assert 0<hi-alto*10**12<1 and 0<bajo*10**12-lo<1
            assert b14-1<F(t*lo,10**12)<b14
            print('Cotas confirmadas',r,lo,hi,b14)
            for s in (22,23,36,37,56,99):
                i=11*s
                w=7*s
                res=((17*pow(3,-w,8)<<(i-16))-(r+17)//65536)*pow(9,-1,2**(i-13))%2**(i-13)
                n=r+589824*res
                V=(n+17)>>i
                assert V*(1<<i)==n+17
                d,b=((3*(w-1)//2,7) if w%2 else ((3*w-4)//2,5))
                y=(1<<d)*V-b
                assert 0<y<n
                Y,W=n,y
                g=h=0
                for _ in range(i):
                    g+=Y%2;Y=(3*Y+1)//2 if Y%2 else Y//2
                for _ in range(d):
                    h+=W%2;W=(3*W+1)//2 if W%2 else W//2
                assert g==w and h==w-1 and Y==3*W+4 and Y%8==0 and Y>=4*n
                for _ in range(3):
                    Y=(3*Y+1)//2 if Y%2 else Y//2
                    W=(3*W+1)//2 if W%2 else W//2
                assert Y==W
    print('30 empalmes por iteración independiente')


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for t in ['datos','salida']:
        p.add_argument('--'+t,type=Path,required=True)
    if not __debug__:p.error('se necesitan comprobaciones')
    prueba(p.parse_args())
