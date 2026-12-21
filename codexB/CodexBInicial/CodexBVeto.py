"""Codex B. Aplica el filtro temprano a los tres saldos del vecino sin volver a contar sus retiradas."""
from pathlib import Path
from argparse import ArgumentParser
from collections import Counter
from csv import reader,writer

def hacer(op):
    k=op.k
    m=3**k
    g=memoryview((op.tablas/f'ganancia{k}').read_bytes()).cast('H')
    t=memoryview((op.tablas/f'ganancia{k+1}').read_bytes()).cast('H')
    assert len(g)==m and len(t)==3*m and k<=16
    def prefijo(x):
        z,w,f=43046721*(1+x//65536)-1,16,1
        for j in range(16,op.fecha):
            s=7863*w-4961*j
            r=z%m
            if s<=0 or g[r]>s:
                return 3
            f|=int(s<=7863)
            if f==3:
                return 3
            b=z&1
            if z%3==1:
                if f&(1<<b):
                    return 3
                f=0
            if b:
                if t[3*r+1]>s+7863:
                    return 3
                f|=int(g[(z//2)%m]>s-4961)
                f|=int(t[3*r+2]>s+7863)*2
                if f==3:
                    return 3
                z=3*z+1
                w+=1
            z//=2
        return f
    c=Counter()
    with op.entrada.open() as e,op.salida.open('w') as s:
        if op.fecha==34:
            filas=reader(e)
            cab=next(filas)
            assert cab==['cabecera','libre','izquierda','derecha']
            wr=writer(s,lineterminator='\n')
            wr.writerow(cab)
        else:
            filas=(l.split() for l in e)
        for i,fila in enumerate(filas):
            x,u,l,r=map(int,fila)
            assert x%65536==65535 and x<2**op.fecha and max(l,r)<=u<=l+r
            if op.fecha==34:
                assert x==65536*i+65535
            if u:
                a=prefijo(x)
                c[a]+=1
                if a==1:
                    u=l
                    r=0
                elif a==2:
                    u=r
                    l=0
                elif a==3:
                    u=l=r=0
                if u<int(fila[1]):
                    c['recorte']+=1
            if op.fecha==34:
                wr.writerow((x,u,l,r))
            else:
                print(x,u,l,r,file=s)
    print('Fecha',op.fecha,'k',k,c)

if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    for a in ('entrada','salida','tablas'):
        p.add_argument('--'+a,type=Path,required=True)
    p.add_argument('--k',type=int,required=True)
    p.add_argument('--fecha',type=int,required=True)
    if not __debug__:
        p.error('Se requieren comprobaciones activas')
    hacer(p.parse_args())
