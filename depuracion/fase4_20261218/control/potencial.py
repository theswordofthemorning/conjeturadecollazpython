"""Cotas inferiores verificables para la probabilidad de reunión sin descender."""
from argparse import ArgumentParser
from bisect import bisect_right as indice
from fractions import Fraction as F
from pathlib import Path


def cambios(B, L):
    nodos = {F(0),F(1),F(3,2),F(2),F(3),F(B,2),F(B)}
    for j in range(L+1):
        t = F(2**j)
        while 3*t>=2:
            if 1 <= t <= B:
                nodos.add(t)
            if 3*t/2 <= B:
                nodos.add(F(3,2)*t)
            t = F(t,3)
    return sorted(nodos)


def transiciones(malla):
    for i,t in enumerate(malla):
        if t < 1:
            yield []
            continue
        v = malla[i+1] if i+1<len(malla) else None
        opciones = {t}
        for r in malla:
            for q in (2*r,F(2,3)*r):
                if t<q and (v is None or q<v):
                    opciones.add(q)
        yield [(indice(malla,q/2)-1,indice(malla,3*q/2)-1) for q in sorted(opciones)]


def iterar(malla, unidad):
    a = [0]*len(malla)
    b = [unidad if 1<=x<F(3,2) else 0 for x in malla]
    saltos = list(transiciones(malla))
    for n in range(1,100000):
        u, v = list(a), list(b)
        for i in range(1,len(malla)-1):
            u[i] = min(b[c]+b[d] for c,d in saltos[i])//2
            if malla[i]>=F(3,2):
                v[i] = min(a[c]+b[d] for c,d in saltos[i])//2
        # Una misma cota en toda la cola. Para x≥B ambos hijos tienen
        # altura al menos B/2. En [B/2,B) valen las cotas de la tabla.
        i0 = indice(malla,malla[-1]/2)-1
        u[-1] = v[-1] = min(min(u[i0:-1]),min(v[i0:-1]))
        if a==u and b==v:
            return n,a,b
        a,b=u,v
    raise AssertionError("No converge")


def resultado(B, L, unidad, archivo=None):
    malla = cambios(B,L)
    n,a,b = iterar(malla,unidad)
    def cota(x):
        i = indice(malla,x)-1
        return min(min(a[i:]),min(b[i:]))
    print("B",B,"L",L,"celdas",len(malla),"iteraciones",n,"mínimos desde 1,2,4",cota(1),cota(2),cota(4))
    if archivo:
        with archivo.open("w") as f:
            print("num,den,r1,r2",file=f)
            for x,v,w in zip(malla,a,b):
                print(x.numerator,x.denominator,v,w,sep=",",file=f)


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--ensayos",required=True,nargs="+")
    p.add_argument("--unidad",required=True,type=int)
    p.add_argument("--tabla",type=Path)
    o = p.parse_args()
    print("Unidad",o.unidad)
    for j,prueba in enumerate(o.ensayos):
        B,L = map(int,prueba.split(","))
        assert B>=4 and L>=0
        resultado(B,L,o.unidad,o.tabla if j==len(o.ensayos)-1 else None)
