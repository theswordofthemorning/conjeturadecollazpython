"""¿Cuánto hay que especificar del origen para que toda la clase sea nueva?"""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from control_copa_radios import contar
from control_meseta import iterar
from control_primer_plazo import palabras, visitas, reuniones
from control_radio_minimo import M, umbral
from control_salida_ocho import escribir
from verificar_desplazados import codigos


def decidir(X,L,b,votos):
    s = ((X+1)&-(X+1)).bit_length()-1
    assert s<L
    mascara = b&((1<<s)-1)
    if not mascara:
        return L,X
    W = (3**s*((X+1)>>s))%(1<<21)
    paso = 1<<(L-s-1)
    posibles = votos[W//2%paso::paso]&mascara
    if posibles.all():
        return None
    # Con h-L cifras extra se elige una columna de los restos de W.
    for e in range(max(0,s+21-L)+1):
        reglas = posibles.reshape(-1,1<<e).any(axis=0)
        if not reglas.all():
            j = int(reglas.argmin())
            k = (j-W//2//paso)*pow(3,-s,1<<e)%(1<<e)
            return L+e,X+(k<<L)
    raise ValueError(X)


def elegir(tabla,fila,L,votos):
    r,x,w,a,b,_,_,_ = fila
    mejor = None
    for v in sorted(visitas(tabla,r,x,w,((1<<L)-1)//6)):
        if not contar(0,v[0],L):
            continue
        _,d,j,m,B = v
        for i in range(8):
            if (a>>i)&1:
                continue
            for X in reuniones(8*(abs(d)//8+1)+i,d,3,L):
                caso = decidir(X,L,b,votos)
                if caso is None:
                    continue
                h,z = caso
                t = umbral(r,m,B)
                u = t+(z-x-3**(w+2)*t)*pow(3,-w-2,1<<h)%(1<<h)
                n = r+M*u
                menor = m+B*u
                y = iterar(n,16+L)[0]
                assert 0<menor<n and iterar(menor,j+L)[0]==y
                if mejor is None or h<mejor[0]:
                    mejor = [h,v,[u,n,menor,y]]
                if h==L:
                    return mejor
    return mejor


def ejecutar(salida):
    tabla = palabras()
    votos = codigos()
    grupos = Counter()
    datos = list(map(json.loads,(salida/'primer_plazo_20261215.jsonl').read_text().splitlines()))
    radios = list(map(json.loads,(salida/'radios_minimos_20261215.jsonl').read_text().splitlines()))
    with (salida/'cifras_plazo_20261215.jsonl').open('w') as f:
        for fila,(r,_,G,_,_,_,_,_,(_,E,_,h,_)) in zip(radios,datos,strict=True):
            assert r==fila[0] and E<=G
            if E==G:
                grupos[h-E,0,0] += 1
                continue
            origen = elegir(tabla,fila,E,votos)
            assert E<=origen[0]<=h
            for R in range(E,G+1):
                corto = elegir(tabla,fila,R,votos)
                if corto[0]==R:
                    break
            assert R<=min(G,origen[0])
            grupos[h-E,origen[0]-E,R-E] += 1
            escribir(f,[r,E,G,origen,corto])
    print('Exceso del testigo anterior, mínimo con fecha fija, mínimo dejando crecer el reloj')
    print(sorted(grupos.items()))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    ejecutar(parser.parse_args().salida)
