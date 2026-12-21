"""Codex B. Un solo padre, con fecha ternaria 16 y sólo las parejas de 34."""
from argparse import ArgumentParser, Namespace
from decimal import Decimal,getcontext
from pathlib import Path
from sys import path
from collections import Counter
getcontext().prec=48
R=176379
A=45307
N=589824
M=3**14

def paso(y):
    return y//2 if y%2==0 else (3*y+1)//2

def trayectoria(x,j):
    w=0
    for _ in range(j):
        w+=x%2
        x=paso(x)
    return x,w

def columnas():
    z,w=trayectoria(R,16)
    assert w==14 and z%59049==59048
    retiradas=bytearray(M)
    def retroceder(y,c,t,base,faltan):
        # Visitante de y+cq para el origen R+N(t+base q).
        assert 0<y<c and 0<=t<base<=M
        if c<=base*N and y<R+N*t:
            retiradas[t::base]=b'\x01'*(M//base)
            return
        if not faltan or (c<<faltan)>base*N*3**faltan:
            return
        if c%3==0:
            if y%3==2:
                retroceder((2*y-1)//3,2*(c//3),t,base,faltan-1)
        else:
            # Cada impar inverso que supera los tritos conocidos
            # selecciona uno de los tres subíndices de q.
            i,=(i for i in range(3) if (y+c*i)%3==2)
            retroceder((2*(y+c*i)-1)//3,2*c,t+i*base,3*base,faltan-1)
        retroceder(2*y,2*c,t,base,faltan)
    for y,v in ((z,w),(3*z+z%3,w+1)):
        retroceder(y,3**(v+2),0,1,v+16)
    return M-sum(retiradas)

def calcular(op):
    path.insert(0,str(op.control.resolve()))
    from inicioDesdeCero import Consulta
    assert R%65536==A
    z,w=trayectoria(A,6)
    c=3**w<<10
    assert z%2 and 1<z and (z<2*A+1 and c<=2*65536 or
                             2<z<3*A+2 and z%3==2 and c%3==0 and c<=3*65536)
    assert all(trayectoria(A,i)[0]%2 for i in range(6,16))
    p,w=trayectoria(A,16)
    assert w==14 and p%59049==59048
    a=Consulta(Namespace(inversas=op.inversas,respuestas=None))
    llaves=Counter({(16,w,p%59049,2):1})
    vistas=set()
    for linea in op.pares.read_text().splitlines():
        x,y=map(int,linea.split())
        if x%65536!=A:
            continue
        assert 0<y<x<2**34 and x not in vistas
        assert trayectoria(x,34)==trayectoria(y,34)
        vistas.add(x)
        a.pedidos.clear()
        a.prefijo(x,34,1)
        if a.pedidos:
            k,=a.pedidos
            llaves[k]-=1
    assert len(vistas)==4119
    if not op.cuentas:
        with op.pedidos.open("w") as f:
            for k in sorted(llaves,reverse=True):
                print(*k,file=f)
        return
    print('Resto y peso en 6, incremento del sitio',z,trayectoria(A,6)[1],c)
    print('Parejas, consultas distintas y restas binarias',len(vistas),len(llaves),1-sum(llaves.values()))
    t=columnas()
    print('Columnas restantes en 16 con b=14',t)
    assert t==3846605
    for archivo in op.cuentas:
        valores={tuple(v[:4]):v[4] for v in
                 (list(map(int,l.split())) for l in archivo.read_text().splitlines())}
        assert set(llaves)==set(valores)
        n=sum(v*valores[k] for k,v in llaves.items())
        assert n>0
        den=M<<373
        print('Binarias',n)
        print('Abiertas por mil millones',f'{Decimal(n*t)*10**9/den:.15f}')
        print('Margen frente al umbral (den - 10^7 abiertas)',den-10**7*n*t)
        print('Piso de cobertura',Decimal((den-n*t)*10**14//den)/10**12)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for nombre in ('control','inversas','pares','pedidos'):
        p.add_argument('--'+nombre,type=Path,required=True)
    p.add_argument('--cuentas',type=Path,nargs='+')
    if not __debug__:
        p.error('Se necesitan comprobaciones activas')
    calcular(p.parse_args())
