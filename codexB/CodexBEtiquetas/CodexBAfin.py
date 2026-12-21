"""Codex B. La segunda vía compara los dos coeficientes, sin formar rutas."""
from csv import reader
from pathlib import Path
from sys import argv

def calcular(padres,breves,largos):
    # Tabla de once pasos. El cociente alto se transporta por la pendiente.
    def par(x):
        x0,w=x,0
        for _ in range(11):
            w+=x%2
            x=(3*x+1 if x%2 else x)//2
        return x,3**w
    salto=[par(x) for x in range(2048)]
    def imagen(x,j):
        m=9
        while j>=11:
            b,a=salto[x%2048]
            x=b+a*(x>>11)
            m*=a
            j-=11
        while j:
            m*=3**(x%2)
            x=(3*x+1 if x%2 else x)//2
            j-=1
        return x,m
    tabla={}
    for l in padres.read_text().splitlines():
        r=int(l.split()[0])
        tabla.setdefault(r%65536,[]).append(r)
    assert len(tabla)==1360 and all(len(t)==5 for t in tabla.values())
    grupos=[[],[],[],[],[]]
    def anotar(x,j,k):
        den=1<<(j-16)
        u=pow(9,-1,den)
        assert x<2**j
        for r in tabla[x%65536]:
            t=((x-r)//65536*u)%den
            y=r+589824*t
            assert y%2**j==x
            z,g=imagen(y,j)
            p=z+(g<<64)
            assert z<1<<64 and g<1<<64
            grupos[k].append(p)
            grupos[4].append(p)
            if r in (212383,262143):
                grupos[k-1].append(p)
    with breves.open() as f:
        for l in f:
            x,u,a,b=map(int,l.split())
            assert u>0 and max(a,b)<=u
            anotar(x,23,1)
    with largos.open() as f:
        r=reader(f)
        assert next(r)==['cabecera','libre','izquierda','derecha']
        for x,u,a,b in r:
            if int(u):
                anotar(int(x),34,3)
    print('grupo,bits,distintas,total')
    for i,g in enumerate(grupos):
        for j in range(1,41):
            mascara=((1<<j)-1)*((1<<64)+1)
            print(i,j,len({p&mascara for p in g}),len(g),sep=',',flush=True)
if __name__=='__main__':
    assert __debug__
    calcular(*map(Path,argv[1:]))
