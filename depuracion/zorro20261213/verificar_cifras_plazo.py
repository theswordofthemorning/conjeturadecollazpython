"""Revisar las cifras de exclusión y agotar los casos de demora con el origen físico."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json
import numpy as np

from verificar_bloques import avanza
from verificar_primer_plazo import orbitas, candidatos
from verificar_salida_ocho import salidas


def falta(X,h,b,votos):
    s = ((X+1)&-(X+1)).bit_length()-1
    assert s<h
    W = 3**s*((X+1)>>s)%(1<<min(21,h-s))
    return not np.any(votos[W//2::1<<(h-s-1)] & (b&((1<<s)-1)))


def comprobar(fila,L,registro,votos):
    r,x,w,a,b,_,_,_ = fila
    h,(_,d,j,m,B),(t,n,menor,y) = registro
    assert h>=L and 0<menor<n and menor==m+B*t and n==r+589824*t
    X = avanza(n,16)[0]
    assert not (a>>(X%8))&1 and falta(X,h,b,votos)
    assert avanza(menor,j)[0]==X+d and avanza(X,L)==avanza(X+d,L)
    assert avanza(X,L)[0]==y


def agotar(fila,tabla,L,h,votos):
    # Si no basta h, tampoco bastan menos cifras. Aquí h<=15.
    r,x,w,a,b,_,_,_ = fila
    assert L<=h<=15
    D = {v[1] for v in candidatos(r,x,w,tabla,L)}
    tam = 1<<h
    paso = tam+max(map(abs,D))
    y = np.arange(2*tam-paso,3*tam+paso,dtype=np.int64)
    peso = np.zeros_like(y)
    for i in range(L):
        bit = y&1
        peso += bit
        y = (y>>1)+bit*(y+1)
    acierto = np.zeros(tam,dtype=bool)
    ini = slice(paso,paso+tam)
    for d in D:
        fin = slice(paso+d,paso+d+tam)
        acierto |= (y[ini]==y[fin]) & (peso[ini]==peso[fin])
    for X in map(int,np.nonzero(acierto)[0]):
        assert (a>>(X%8))&1 or not falta(X,h,b,votos)


def ejecutar(ruta):
    votos = salidas(ruta)
    tabla = orbitas()
    padres = {f[0]:f for f in map(json.loads,(ruta/'radios_minimos_20261215.jsonl').read_text().splitlines())}
    extras = {f[0]:f[1:] for f in map(json.loads,(ruta/'cifras_plazo_20261215.jsonl').read_text().splitlines())}
    grupos = Counter()
    for r,_,G,v,_,ejemplo,_,_,(_,E,_,_,_) in map(json.loads,(ruta/'primer_plazo_20261215.jsonl').read_text().splitlines()):
        if G==E:
            comprobar(padres[r],E,[E,v,ejemplo],votos)
            grupos[0,0] += 1
            continue
        e,g,antes,despues = extras.pop(r)
        assert (e,g)==(E,G)
        h,k = antes[0],despues[0]
        comprobar(padres[r],E,antes,votos)
        comprobar(padres[r],k,despues,votos)
        assert E<=k<=min(G,h)
        if h>E:
            agotar(padres[r],tabla,E,h-1,votos)
        if k>E:
            agotar(padres[r],tabla,k-1,k-1,votos)
        grupos[h-E,k-E] += 1
    assert not extras and sum(grupos.values())==1918
    print('Control físico. Exceso mínimo con reloj fijo o variable',sorted(grupos.items()))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta',type=Path,required=True)
    ejecutar(parser.parse_args().ruta)
