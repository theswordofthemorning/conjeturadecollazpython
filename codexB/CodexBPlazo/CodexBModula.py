"""Codex B. Primeros diez pasos de la inversión con el coste exacto del primer cruce."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

G=F(2**26,3**16)


@lru_cache(maxsize=None)
def peso(l, n):
    if l <= 1:
        return F(1)
    if n == 0:
        return 1/l**2
    return peso(2*l,n-1)+peso(2*l/3,n-1)/3


def literal(l, n):
    # Partición en palabras completas de longitud n. El cilindro que cruza en t
    # se cuenta en cada terminación con factor 2^(t-n).
    total=F(0)
    for mask in range(2**n):
        w=0
        for k in range(1,n+1):
            w+=(mask>>(k-1))&1
            if 2**k*l<=3**w:
                total+=F(1,3**w*2**(n-k))
                break
        else:
            total+=F(3**w,4**n)/l**2
    return total


def coste(fila, precios):
    d=int(fila["j"])+34
    alto=G*256
    cola=F(d+8,5)/alto+F(4,3)/alto**2
    return sum(precios[i]*int(fila["a"+str(i)]) for i in range(8))+cola


def analizar(op):
    precios=[peso(G*2**i,10) for i in range(8)]
    viejos=[peso(G*2**i,0) for i in range(8)]
    assert precios==[literal(G*2**i,10) for i in range(8)]
    assert all(a<=b for a,b in zip(precios,viejos))
    print("Precios por dos vías a 10 pasos",*(str(c) for c in precios))
    assert op.centros.read_bytes()==op.contraste.read_bytes()
    superan=[]
    costes={}
    por_nivel=Counter()
    with op.columnas.open() as f,op.centros.open() as g:
        for r,c in zip(DictReader(f),DictReader(g),strict=True):
            assert c["tipo"]=="plazo" and c["b"]=="14" and c["s0"]=="26"
            assert all(r[k]==c[k] for k in ("id","nodo","j","w"))
            t=coste(c,precios)
            p=int(r["padre"])
            q=int(r["t"])
            j=int(r["j"])
            assert 0<t<1
            assert (p,q,j) not in costes
            costes[p,q,j]=t
            if coste(c,viejos)>=1:
                superan.append((p,q,j))
            if j<600:
                for b in range(int(r["desde"]),int(r["hasta"])+1):
                    por_nivel[b]+=1
    print("Filas",len(costes),"con coste inicial de uno o más",superan)
    assert len(costes)==1503 and superan==[(381607,62892836,389)]
    peor=max(costes,key=costes.get)
    assert costes[peor]<F(982,1000)
    for k in (peor,(287983,22345527,687)):
        print("Padre, t y fecha",*k,"coste",costes[k],"<",(costes[k]*10**9)//1+1,"/10^9")
    assert sum(por_nivel.values())==16975
    print("Nuevas por nivel",*(por_nivel[n] for n in range(15)))
    print("Nuevas en 373",sum(por_nivel.values()),"previas",102000-sum(por_nivel.values()))
    print("Todos los costes son menores que uno")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    for nom in ("centros","contraste","columnas"):
        p.add_argument("--"+nom,required=True,type=Path)
    if not __debug__:
        p.error("Se requieren comprobaciones activas")
    analizar(p.parse_args())
