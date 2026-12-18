"""Segundo cálculo de los certificados por bloques entre dos impares."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path
import csv
import sys

from racha6 import avanzar


M = 589824<<11
PREC = 10**12
TRES = tuple(3**i for i in range(37))
FIN = 41


def redondear(x):
    return (x.numerator*PREC+x.denominator-1)//x.denominator


def verificar_pesos(fichero,lab,plazo):
    sys.path.insert(0,str(lab))
    from rachas_sin_tope import negativas
    from cola_tres import cola
    cuentas = Counter()
    ramas = [(0,1)]
    for z,i,r in negativas(36):
        cuentas[r] += 1
        if r<21:
            ramas.append((r,z))
    esperado = {}
    for i in range(36):
        esperado["n",i] = cuentas[i]
    for j in range(31,FIN+1):
        esperado["c",j-27] = redondear(cola(j-27,plazo,0))
    for e in range(1,22):
        esperado["f",e] = redondear(F(M*M,4**(FIN-e))*F(4,15)**e)
    for e in (20,21):
        cola_r = sum(F(cuentas[i],4**i) for i in range(FIN-e,36))+F(1,2**36)
        esperado["a",e] = redondear(M*M*F(4,15)**e*cola_r)
    datos = {(a,int(i)):int(c) for a,i,c in map(str.split,fichero.read_text().splitlines())}
    assert esperado==datos
    return datos,ramas


def calcular(n,sitio,e,pesos,ramas,raices):
    # Sólo apilar el final de cada bloque. Si la entrada admite alguna
    # inversión impar, dejar además una frontera de puros pares.
    cuenta = [0]*22
    cierre = [0]*(FIN+1)
    nodos = 0
    for r,z in ramas:
        if r+e>=FIN:
            continue
        pila = [(((sitio+1)<<r)-z,e,r)]
        while pila:
            y,v,j = pila.pop()
            nodos += 1
            assert y>=n and (TRES[v]<<j)>=M
            if not v:
                assert j>=31
                cierre[j] += 1
                if j<=38:
                    raices.append((y,j))
            elif y%3:
                cuenta[v] += 1
                for b in range(1 if y%3==2 else 2,FIN-j-v+1,2):
                    pila.append((((y<<b)-1)//3,v-1,j+b))
    total = pesos["a",e]+sum(pesos["f",v]*cuenta[v] for v in range(1,e+1))
    return total+sum(pesos["c",j-27]*cierre[j] for j in range(31,FIN+1)),nodos


@lru_cache(None)
def palabras(j,Q):
    # 3^q m = 2^d (y+2^j k) - b. Los pares desplazan b sin aumentar q.
    codigos = []
    tope = (M*TRES[Q]).bit_length()-1-j-Q
    pila = [(0,0,0)]
    while pila:
        q,d,b = pila.pop()
        if 2**(j+d)<M*TRES[q]:
            codigos.append((TRES[q],b*pow(2,-j-d,TRES[q])))
        elif q<Q:
            for b1 in range(1,tope+q-d+2):
                pila.append((q+1,d+b1,(b<<b1)+TRES[q]))
    return codigos


def solapes(raices,Q):
    assert Q in (0,10,14)
    if not Q:
        return 0,0
    union = bytearray(TRES[Q])
    bruto = 0
    for y,j in raices:
        c = y*pow(2,-j,TRES[Q])
        for u,b in palabras(j,Q):
            bruto += TRES[Q]//u
            union[(b-c)%u::u] = bytes([1])*(TRES[Q]//u)
    return bruto,union.count(1)


def salida(n,m,s):
    # Buscar primero el bit más bajo que falta y seguir las dos rutas.
    k = 0
    for i in range(s):
        if (m+TRES[19]*k+1)>>i&1:
            k += 1<<i
    for r in range(4):
        v = k+(r<<s)
        a = m+TRES[19]*v
        z,w = avanzar(a,s)
        assert w==s
        if z%4==2:
            break
    else:
        raise AssertionError("Falta la salida")
    g = n+M*v
    h = 29+s
    y,u = avanzar(g,h)
    assert (u,3*z+2)==(18+s,4*y) and avanzar(a,s+2)==(y,s+1)
    if s==0:
        assert 0<y<g
    elif s==1:
        assert 0<z//2<g<y and avanzar(z//2,1)==(y,1)
    else:
        assert 0<a<g<=z//2
    return v


def verificar(padres,tabla,pesos,lab,plazo,hasta):
    costes,ramas = verificar_pesos(pesos,lab,plazo)
    assert 3**18*M==TRES[20]*2**27
    assert M<=9*TRES[19]//8 and M>TRES[19]
    cotas = []
    usos = Counter()
    residentes = [int(r.split()[0]) for r in padres.read_text().splitlines()]
    assert len(residentes)==len(set(residentes))==6800
    nodos = 0
    with tabla.open() as f:
        lector = csv.reader(f)
        next(lector)
        for r,fila in zip(residentes,lector,strict=True):
            a,b,n,x,m,c,d,q,g,u,v = map(int,fila)
            assert a==r and 2<=b<2048 and n==a+589824*b and n>2**20
            assert (x,18)==avanzar(n,27) and x==3*m+2 and 8*n<=9*m<9*n
            assert avanzar(n+M,27)==(x+TRES[20],18)
            raices = []
            t0,j0 = calcular(n,x,20,costes,ramas,raices)
            t1,j1 = calcular(n,3*x+2,21,costes,ramas,raices)
            assert (t0,t1)==(c,d) and c+d<420000000000
            assert (g,u)==solapes(raices,q)
            assert c+d-(g-u)*PREC//TRES[q]==v and 3*v<PREC
            nodos += j0+j1
            usos[q] += 1
            cotas.append((v,r,b))
            for s in range(hasta+1):
                salida(n,m,s)
            if r==212383:
                print("Piloto",b,n,x,m,v,"clases iniciales de k",
                      *(salida(n,m,i) for i in range(9)))
    print(len(cotas),"padres. Nodos en el control por bloques",nodos)
    print("Cifras usadas para descontar solapes",sorted(usos.items()))
    print("Cotas en billonésimas, padre y b. Mínimo",min(cotas),"máximo",max(cotas))
    print("Primeras salidas por padre cotejadas",hasta+1)


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("padres","tabla","pesos","lab"):
        p.add_argument("--"+nombre,required=True,type=Path)
    p.add_argument("--plazo",required=True,type=int)
    p.add_argument("--hasta",required=True,type=int)
    verificar(**vars(p.parse_args()))
