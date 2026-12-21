"""Comprobación independiente en B=19 por las dos primeras fechas y la referencia."""
from argparse import ArgumentParser
from pathlib import Path
import csv


def paso(x):
    return x//2 if x%2==0 else (3*x+1)//2


def ruta(x,n):
    peso=0
    for _ in range(n):
        peso+=x%2
        x=paso(x)
    return x,peso


def centros():
    for L in range(41):
        for r in range(1,2**L//3**19+1):
            u,w=ruta(r,L)
            if w<=19 or u>=3**(w-19):
                continue
            s=w-19
            # Usar directamente la traslación a un positivo.
            x=2**(4*s)-1
            if ruta(3**s*x+u,4*s)==(3**(4*s)-1,3*s):
                yield L,r,s,u


def comparar(H,x,m):
    assert 0<m<x and x%3**19==0 and (x+1)%(2**H)==0
    y=ruta(x,H)[0]
    assert ruta(m,H+55)[0]==y
    # La primera coincidencia con ese desfase es en la fecha dos.
    a,b=x,ruta(m,55)[0]
    for i in range(H+1):
        assert (a==b)==(i>=2)
        a,b=paso(a),paso(b)
    assert 3**16*(m+1)==2**16*(2**39*(x//3**19)+252)


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--tabla",required=True,type=Path)
    p.add_argument("--fechas",required=True,type=int,nargs="+")
    op=p.parse_args()
    with op.tabla.open() as f:
        fila,=[r for r in csv.DictReader(f) if int(r["B"])==19]
    comparar(*[int(fila[a]) for a in ("H","x","m")])
    c=list(centros())
    assert [(L,r,s) for L,r,s,u in c if L<=39]==[(39,251,2)]
    assert min(L for L,r,s,u in c if s==1)==40
    print("centros L <= 40", c)
    for H in op.fechas:
        assert H>=2
        # Resolver primero la congruencia binaria, luego la ternaria.
        b=(-pow(3**19,-1,2**H))%2**H
        j=(-(2**39*b+252)*pow(2**(39+H),-1,3**16))%3**16
        X=b+2**H*j
        assert X%3**16==26602515 and X%27==9
        for q in [0,1,2,23,123456789]:
            Y=X+2**H*3**16*q
            x=3**19*Y
            m=2**16*((2**39*Y+252)//3**16)-1
            comparar(H,x,m)
        print("H",H,"X inicial",X)
