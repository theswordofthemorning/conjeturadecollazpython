"""Contar el encuentro por la diferencia de pesos y la diferencia ajustada."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import json

from control_meseta import iterar
from control_salida_ocho import escribir

BASE = Fraction(2615896216379,7301444403200)
M = 589824


def pasar(g,d,u):
    # El segundo sitio es 3^g veces el primero más d. El primer
    # sitio lee u. Si las pendientes se cruzan se intercambian.
    v = (u+d)%2
    h = g+v-u
    if h<0:
        return 1,(1-3*d)//2
    z = (3**v*d+v-3**h*u)//2
    return h,abs(z) if h==0 else z


def contar(g,d,l):
    if g==d==0:
        return 1<<l
    if g>l or l==0 or -6*d>1<<l:
        return 0
    if g==0:
        if 6*d>=1<<l:
            return 0
    elif d>(3**g-2**g)<<(l-g):
        return 0
    return bifurcar(g,d,l)


@cache
def bifurcar(g,d,l):
    return contar(*pasar(g,d,0),l-1)+contar(*pasar(g,d,1),l-1)


def estado(x,d,h):
    a,s = iterar(x,h)
    b,t = iterar(x+d,h)
    if s>t:
        return s-t,a-3**(s-t)*b
    if s==t:
        return 0,abs(b-a)
    return t-s,b-3**(t-s)*a


@cache
def disponibles(d,binario,niveles):
    # Antes de la primera salida disponible. Los ocho niveles
    # y el corte 19 no pueden estar cubriendo estos mismos orígenes.
    k = (niveles&-niveles).bit_length()
    h = max(3,k)
    assert 1<=k<=8
    inicio = (abs(d)//(1<<h)+1)<<h
    return h,[(x,estado(x,d,h)) for x in range(inicio,inicio+(1<<h))
              if not (binario>>(x%8)&1) and (x+1)%(1<<k)]


def testigo(r,x,w,final,t,h,primero,L):
    _,d,j,m,B = final
    for i in range(h,L):
        if not contar(*estado(primero,d,i+1),L-i-1):
            primero += 1<<i
    a = (primero-x)*pow(3,-(w+2),1<<L)%(1<<L)
    if a<t:
        a += 1<<L
    n = r+M*a
    b = m+B*a
    assert 0<b<n and iterar(n,16+L)[0]==iterar(b,j+L)[0]
    return [a,n,b,iterar(b,j+L)[0]]


def ejecutar(salida,plazos):
    filas = list(map(json.loads,(salida/'radios_minimos_20261215.jsonl').read_text().splitlines()))
    assert len(filas)==1918 and all(8<=L<=41 for L in plazos)
    acumulados = [0]*len(plazos)
    ganan = [0]*len(plazos)
    por_peso = Counter()
    L = plazos[-1]
    with (salida/'copa_radios_20261215.jsonl').open('w') as f:
        for r,x,w,previo,niveles,_,final,t in filas:
            h,casos = disponibles(final[1],previo,niveles)
            cuentas = []
            for i,l in enumerate(plazos):
                total = sum(contar(g,d,l-h) for a,(g,d) in casos)
                cuentas.append(total)
                acumulados[i] += total
                ganan[i] += int(total>0)
            por_peso[w] += cuentas[-1]
            visita = None
            if cuentas[-1]:
                primero = next(a for a,(g,d) in casos if contar(g,d,L-h))
                visita = testigo(r,x,w,final,t,h,primero,L)
            escribir(f,[r,cuentas,visita])
    escala = 6800<<41
    print('Pasos, padres con ganancia, clases nuevas, fracción añadida y unión')
    with (salida/'cruce_radios_20261215.jsonl').open('w') as f:
        for l,g,s in zip(plazos,ganan,acumulados,strict=True):
            incremento = Fraction(s,6800<<l)
            union = BASE+incremento
            assert (BASE*escala).denominator==1
            print(l,g,s,incremento,union,float(union))
            escribir(f,dict(serie='cruce_radios',fecha='2026-12-15',indice=l,plazo=1,
                             total=escala,formula=int(BASE*escala),copa=s<<(41-l),ambas=0))
    print('Clases nuevas por peso al último plazo',sorted(por_peso.items()))
    print('Estados bifurcados',bifurcar.cache_info().currsize)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--plazos',type=int,nargs='+',required=True)
    args = parser.parse_args()
    ejecutar(args.salida,args.plazos)
