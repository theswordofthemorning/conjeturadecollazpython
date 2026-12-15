"""Primer plazo de una visita desplazada, sin fijar un radio de exploración."""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path
import json

from control_copa_radios import bifurcar, contar, disponibles, estado, testigo
from control_radio_minimo import M, umbral
from control_salida_ocho import escribir
from verificar_desplazados import codigos
from control_meseta import iterar


def palabras():
    tabla = defaultdict(list)
    for j in range(20):
        for v in range(min(18,j)+1):
            if (1<<j)*3**max(0,14-v)>M:
                continue
            # Las posiciones de los impares determinan el numerador
            # aditivo y el único resto del origen de esta palabra.
            paso = 1<<j
            alto = 3**v
            inverso = pow(alto,-1,paso)
            filas = []
            for pos in combinations(range(j),v):
                s = sum((1<<i)*3**(v-k-1) for k,i in enumerate(pos))
                b = -s*inverso%paso
                y = (alto*b+s)//paso
                q,a = divmod(y,alto)
                filas.append((a,b-paso*q))
            filas.sort()
            for w in range(max(v-2,12),17):
                B = paso*3**(w+2-v)
                if B<=M:
                    tabla[w].append((j,alto,B,filas))
    return tabla


def visitas(tabla,r,x,w,D):
    for j,alto,B,filas in tabla[w]:
        for k in range((x-D)//alto,(x+D)//alto+1):
            centro = x-k*alto
            inicio = bisect_left(filas,(centro-D,))
            fin = bisect_left(filas,(centro+D+1,),lo=inicio)
            for i in range(inicio,fin):
                y,b = filas[i]
                m = b+(k<<j)
                d = y-centro
                if d and (B<M or m<r):
                    yield abs(d),d,j,m,B


def medir(tabla,fila,tope):
    r,x,w,a,b,_,cerca,_ = fila
    libre = None
    for L in range((6*cerca[0]).bit_length(),tope+1):
        D = ((1<<L)-1)//6
        todas = sorted(visitas(tabla,r,x,w,D))
        assert todas[0]==tuple(cerca)
        ganan = []
        for v in todas:
            if not contar(0,v[0],L):
                continue
            if libre is None:
                libre = [L,v]
            h,casos = disponibles(v[1],a,b)
            assert h<=L
            cantidad = sum(contar(g,d,L-h) for i,(g,d) in casos)
            if cantidad:
                ganan.append((v,cantidad))
        if ganan:
            v,total = ganan[0]
            h,casos = disponibles(v[1],a,b)
            primero = next(i for i,(g,d) in casos if contar(g,d,L-h))
            t = umbral(r,*v[-2:])
            ejemplo = testigo(r,x,w,v,t,h,primero,L)
            return [r,libre,L,v,total,ejemplo,len(todas),len(ganan)]
    raise ValueError(r)


def reuniones(x,d,h,L):
    if not contar(*estado(x,d,h),L-h):
        return
    if h==L:
        yield x%(1<<L)
    else:
        yield from reuniones(x,d,h+1,L)
        yield from reuniones(x+(1<<h),d,h+1,L)


def disponible(X,L,niveles,votos):
    s = ((X+1)&-(X+1)).bit_length()-1
    assert s<L
    habilitados = niveles & ((1<<s)-1)
    if not habilitados:
        return X,L
    # Levantar el sitio, incluso si el reloj del nivel anterior
    # necesita más cifras que la reunión candidata.
    h = max(L,s+21)
    for i in range(1<<(h-L)):
        z = X+(i<<L)
        W = 3**s*((z+1)>>s)%(1<<21)
        if not (int(votos[W//2]) & habilitados):
            return z,h
    return None


def exacto(tabla,fila,inicio,tope,votos):
    r,x,w,a,b,_,_,_ = fila
    binario = None
    for L in range(inicio,tope+1):
        for v in sorted(visitas(tabla,r,x,w,((1<<L)-1)//6)):
            if not contar(0,v[0],L):
                continue
            _,d,j,m,B = v
            for i in range(8):
                if (a>>i)&1:
                    continue
                for X in reuniones(8*(abs(d)//8+1)+i,d,3,L):
                    if binario is None:
                        binario = L
                    lectura = disponible(X,L,b,votos)
                    if lectura is None:
                        continue
                    z,h = lectura
                    t = umbral(r,m,B)
                    u = t+(z-x-3**(w+2)*t)*pow(3,-w-2,1<<h)%(1<<h)
                    n = r+M*u
                    menor = m+B*u
                    y = iterar(n,16+L)[0]
                    assert 0<menor<n and iterar(menor,j+L)[0]==y
                    return [binario,L,v,h,[u,n,menor,y]]
    raise ValueError(r)


def ejecutar(salida,tope):
    tabla = palabras()
    datos = list(map(json.loads,(salida/'radios_minimos_20261215.jsonl').read_text().splitlines()))
    resumen = defaultdict(Counter)
    votos = codigos()
    cambios = Counter()
    with (salida/'primer_plazo_20261215.jsonl').open('w') as f:
        for fila in datos:
            dato = medir(tabla,fila,tope)
            r,(l,_),L,v,_,_,_,_ = dato
            extra = exacto(tabla,fila,l,L,votos)
            cambios[extra[0]-l,extra[1]-extra[0],L-extra[1]] += 1
            escribir(f,dato+[extra])
            grupo = resumen[fila[2]]
            grupo['padres'] += 1
            grupo['plazo libre'] = max(l,grupo['plazo libre'])
            grupo['plazo nuevo'] = max(L,grupo['plazo nuevo'])
            grupo['demora por filtro'] += int(l<L)
            grupo['radio mayor'] += int(v[0]>fila[6][0])
            grupo['máxima demora'] = max(L-l,grupo['máxima demora'])
    for w in sorted(resumen):
        print(w,dict(resumen[w]))
    print('Diferencias por corte 19, ocho niveles y filtro conservador', sorted(cambios.items()))
    print('Estados',bifurcar.cache_info().currsize,'prefijos',disponibles.cache_info().currsize)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--tope',type=int,required=True)
    args = parser.parse_args()
    ejecutar(args.salida,args.tope)
