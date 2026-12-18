"""Traslado de las cuatro funciones que añaden contactos al centro del piloto."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from pathlib import Path
import csv
from siete import avanzar, evaluar
from contraste30 import PASO

FORMAS = [(4,202),(3,53),(2,8),(2,-5)]


def resolver(w,z,g,d):
    # Se agrupan todas las divisiones pares antes de cada inversa impar.
    # Para e<0 se han fijado -e cifras del parámetro inicial.
    pila=[(0,z*3**g+d,0,w+g+2)]
    while pila:
        k,x,t,e=pila.pop()
        if e==-7:
            yield t,x<<(30-k)
            continue
        for h in range(1,25-k-e):
            y=x
            b=t
            if e>0:
                if (x<<h)%3!=1:
                    continue
            else:
                c=(1-(x<<h))*pow(2,-k-h,3)%3
                y+=c<<k
                b+=c*3**(-e)
            assert (y<<h)%3==1
            pila.append((k+h,((y<<h)-1)//3,b,e-1))


def calcular(archivo,salida,pruebas):
    padres=[int(x.split()[0]) for x in archivo.read_text().splitlines()]
    assert len(padres)==6800 and padres==sorted(set(padres))
    ramas=[]
    prefijos=[]
    extendidas=defaultdict(set)
    filas=Counter()
    for g,d in FORMAS:
        cs=Counter()
        semilla=set()
        for x in range(1,16385):
            delta,j=evaluar(x,g,d,14)
            if delta==0:
                cs[j]+=1
                semilla.add((j,(x-1)%2**j+1))
        assert len(semilla)==sum(n//2**(14-j) for j,n in cs.items())
        for j,x in sorted(semilla):
            u,y=avanzar(x,j)
            v,z=avanzar(3**g*x+d,j)
            assert u==v+g and y==z
            prefijos.append((g,d,j,x))
        largos={x for j,a in semilla for x in range(a,16385,2**j)}
        assert len(largos)==sum(cs.values())
        print("Forma",g,d,"prefijos",len(semilla),"restos de X",len(largos),"por fecha",sorted(cs.items()))
        por_w=Counter()
        for r in padres:
            w,z=avanzar(r,16)
            elecciones=defaultdict(list)
            for b,m in resolver(w,z,g,d):
                assert 0<m<r+PASO*b and 0<=b<2187
                assert avanzar(m,30)==(w+9+g,3**g*(z+3**(w+2)*b)+d)
                elecciones[b].append(m)
            if elecciones:
                por_w[w]+=1
            for b,ms in elecciones.items():
                ramas.append((r,w,z,g,d,b,min(ms),len(ms)))
                filas[g,d]+=1
                extendidas[r,b].update(largos)
        print("Padres",sum(por_w.values()),"filas",filas[g,d],"pesos",sorted(por_w.items()))
    print("Padres en la unión",len(set(x[0] for x in ramas)),"filas",len(ramas),
          "distintas parejas de padre y resto",len(extendidas),"socios por fila",sorted(Counter(x[-1] for x in ramas).items()))
    print("Prefijos distintos",len(prefijos),"combinaciones sin duplicar",sum(map(len,extendidas.values())))
    assert [x[5] for x in ramas if x[0]==212383]==[807,1828,1538,227]
    for ruta,filas in [(salida,ramas),(pruebas,prefijos)]:
        with ruta.open("w",newline="") as f:
            csv.writer(f,lineterminator="\n").writerows(sorted(filas))


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Mantener las comprobaciones activas")
    p=ArgumentParser()
    for nombre in ("archivo","salida","pruebas"):
        p.add_argument("--"+nombre,type=Path,required=True)
    calcular(**vars(p.parse_args()))
