"""Comprobar cuándo se cruza el nivel del origen con pendientes físicas y el prefijo de t."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from pathlib import Path
import json

from verificar_bloques import avanza
from verificar_copa_radios import libre, reunir

M = 589824


@cache
def prolongar(h,p):
    if h==52:
        return 1
    return sum(prolongar(h+1,r) for r in (p,p*3) if r>2**(h+1))


def medir(x,y,p,q,h):
    # p y q son las pendientes de ambos sitios en el resto del
    # parámetro de origen, quitando el factor común 9.
    if x==y and p==q:
        if p<2**h:
            return 0,0,2**(52-h)
        return prolongar(h,p),2**(52-h),0
    if p<2**h or h==52:
        return 0,0,0
    a,b = p//min(p,q),q//min(p,q)
    return reducir(a*y-b*x,p,q,h)


@cache
def reducir(D,p,q,h):
    a,b = p//min(p,q),q//min(p,q)
    u = abs(D)+1
    x,y = (u,b*u+D) if a==1 else (a*u-D,u)
    assert a*y-b*x==D
    if not reunir(x,y,a,b,52-h):
        return 0,0,0
    totales = [0,0,0]
    for i in (0,1):
        A,s = avanza(x+a*i,1)
        B,t = avanza(y+b*i,1)
        v = medir(A,B,p*3**s,q*3**t,h+1)
        for j in range(3):
            totales[j] += v[j]
    return tuple(totales)


def revisar(fila,previo,testigo):
    r,x,w,a,b,_,(_,d,j,m,B),t = fila
    h = max(3,next(i for i in range(1,9) if b&(1<<(i-1))))
    total = [0,0,0,0]
    for k in range(t,t+2**h):
        n = r+M*k
        X = avanza(n,16)[0]
        if not libre(X,a,b):
            continue
        Y = avanza(m+B*k,j)[0]
        assert Y==X+d
        A,s = avanza(X,h)
        C,z = avanza(Y,h)
        casos = reunir(A,C,3**s,3**z,36-h)
        total[0] += casos
        if not casos:
            continue
        for i in range(1,h):
            assert avanza(X,i)!=avanza(Y,i)
        if any(3**avanza(n,i)[1]<2**i for i in range(1,16+h)):
            continue
        cuenta = medir(A,C,3**(w+s),3**(w+z),16+h)
        for i in range(3):
            total[i+1] += cuenta[i]
    assert total==previo,(r,total,previo)
    assert bool(testigo)==bool(total[1])
    if testigo:
        k,n,u,l,y = testigo
        assert 0<u<n and r+M*k==n and m+B*k==u and 1<=l<=36
        assert avanza(n,16+l)[0]==y==avanza(u,j+l)[0]
        X = avanza(n,16)[0]
        assert libre(X,a,b) and avanza(X,l)==avanza(X+d,l)
        assert all(avanza(X,i)!=avanza(X+d,i) for i in range(l))
        assert all(avanza(n,i)[0]>n and 3**avanza(n,i)[1]>2**i for i in range(1,53))


def ejecutar(salida):
    radios = list(map(json.loads,(salida/'radios_minimos_20261215.jsonl').read_text().splitlines()))
    datos = list(map(json.loads,(salida/'descenso_radios_20261215.jsonl').read_text().splitlines()))
    assert len(datos)==1918
    pesos = Counter()
    for fila,(r,cuenta,ejemplo) in zip(radios,datos,strict=True):
        assert r==fila[0]
        revisar(fila,cuenta,ejemplo)
        if ejemplo:
            pesos[fila[2]] += 1
    print('Control por los orígenes, las pendientes de los sitios y las fechas')
    print('Padres con encuentro sin bajar hasta el final por peso inicial',sorted(pesos.items()))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    ejecutar(parser.parse_args().salida)
