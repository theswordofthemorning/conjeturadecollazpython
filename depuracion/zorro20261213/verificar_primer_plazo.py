"""Contraste físico de las fechas por todos los visitantes de un período."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json
import numpy as np

from verificar_bloques import avanza
from verificar_copa_radios import libre, reunir
from verificar_salida_ocho import salidas

M = 589824


def orbitas():
    # Una vuelta completa módulo 2^j, con origen positivo.
    base = np.arange(1,(1<<19)+1,dtype=np.int64)
    y = base.copy()
    w = np.zeros_like(y)
    filas = {i:[] for i in range(12,17)}
    for j in range(20):
        for i in filas:
            p = i+2
            for v in range(min(j,p)+1):
                B = (1<<j)*3**(p-v)
                if B<=M:
                    ix = (w[:1<<j]==v).nonzero()[0]
                    filas[i].extend((int(b),int(z),j,3**v,B) for b,z in zip(base[ix],y[ix]))
        bit = y%2
        w += bit
        y = (y+bit*(2*y+1))//2
    return filas


def candidatos(r,x,w,tabla,L):
    salida = []
    for b,z,j,p,B in tabla[w]:
        # 6*|z+p*q-x|<2^L, recorrida sin ordenar por residuos.
        inicio = (6*(x-z)-(1<<L))//(6*p)+1
        final = (6*(x-z)+(1<<L)-1)//(6*p)
        for q in range(inicio,final+1):
            m = b+q*2**j
            d = z+p*q-x
            if d and (B<M or m<r):
                salida.append([abs(d),d,j,m,B])
    return sorted(salida)


def sitios(n,m,j,h,L):
    # La siguiente cifra del origen desplaza el centro en 3^p veces
    # esa cifra. Los dos pesos restantes se comprueban por grupos de dos.
    x,w = avanza(n,16)
    y,v = avanza(m,j)
    u,s = avanza(x,h)
    z,t = avanza(y,h)
    if not reunir(u,z,3**s,3**t,L-h):
        return
    if h==L:
        yield x
        return
    yield from sitios(n,m,j,h+1,L)
    yield from sitios(n+(M<<h),m+((2**j*3**(w+2-v))<<h),j,h+1,L)


def fuera(x,L,niveles,votos):
    s = ((x+1)&-(x+1)).bit_length()-1
    assert s<L
    bits = min(L-s,21)
    W = (3**s*((x+1)>>s))%(1<<bits)
    mascara = niveles & ((1<<s)-1)
    return np.any((votos[W//2::1<<(bits-1)] & mascara)==0)


def leer(r,x,w,a,b,v,L,votos):
    D,d,j,m,B = v
    if not reunir(1,1+D,1,1,L):
        return 0,0,0,0
    primer = max(0,(-m)//B+1)
    if B<M:
        primer = max(primer,(m-r)//(M-B)+1)
    assert 0<m+B*primer<r+M*primer
    binario = nuevos = conservador = total = 0
    for X in sitios(r+M*primer,m+B*primer,j,0,L):
        total += 1
        if not (a>>(X%8))&1:
            binario += 1
            if libre(X,a,b):
                conservador += 1
                nuevos += 1
            else:
                nuevos += int(fuera(X,L,b,votos))
    assert total==reunir(1,1+D,1,1,L)
    return total,binario,nuevos,conservador


def comprobar_ejemplo(r,x,w,a,b,v,L,h,ejemplo,votos):
    _,d,j,m,B = v
    t,n,menor,y = ejemplo
    assert r+M*t==n and m+B*t==menor and 0<menor<n
    X = avanza(n,16)[0]
    assert X+d==avanza(menor,j)[0] and avanza(X,L)==avanza(X+d,L)
    assert avanza(X,L)[0]==y and not (a>>(X%8))&1
    s = ((X+1)&-(X+1)).bit_length()-1
    if b&((1<<s)-1):
        assert h>=s+21 and fuera(X,h,b,votos)
    assert h>=L
    for i in (1,7):
        z = avanza(n+M*(i<<h),16)[0]
        assert avanza(menor+B*(i<<h),j)[0]==z+d and avanza(z,L)==avanza(z+d,L)


def verificar(salida):
    tabla = orbitas()
    votos = salidas(salida)
    minimos = list(map(json.loads,(salida/'radios_minimos_20261215.jsonl').read_text().splitlines()))
    datos = list(map(json.loads,(salida/'primer_plazo_20261215.jsonl').read_text().splitlines()))
    assert len(minimos)==len(datos)==1918
    vistos = Counter()
    for base,dato in zip(minimos,datos,strict=True):
        r,x,w,a,b,_,_,_ = base
        R,(l,inicial),L,final,c,ejemplo,total,ganan,(u,e,v,h,testigo) = dato
        assert R==r and 1<=l<=u<=e<=L<=36
        grupo = candidatos(r,x,w,tabla,L)
        vistos_padre = {}
        assert len(grupo)==total
        for i,fecha in enumerate((l,u,e,L)):
            for nivel in (fecha-1,fecha):
                exitos = []
                for prueba in grupo:
                    if 6*prueba[0]>=1<<nivel:
                        break
                    if not reunir(1,1+prueba[0],1,1,nivel):
                        continue
                    if nivel not in vistos_padre:
                        vistos_padre[nivel] = {}
                    cache = vistos_padre[nivel]
                    if prueba[1] not in cache:
                        cache[prueba[1]] = leer(r,x,w,a,b,prueba,nivel,votos)
                    cantidad = cache[prueba[1]][i]
                    if cantidad:
                        exitos.append((prueba,cantidad))
                assert bool(exitos)==(nivel==fecha),(r,i,nivel)
            if i==0:
                assert exitos[0][0]==inicial
            if i==2:
                assert exitos[0][0]==v
            if i==3:
                assert len(exitos)==ganan and exitos[0]==(final,c)
            vistos[i,fecha] += 1
        comprobar_ejemplo(r,x,w,a,b,v,e,h,testigo,votos)
        comprobar_ejemplo(r,x,w,a,b,final,L,L,ejemplo,votos)
        assert libre(avanza(ejemplo[1],16)[0],a,b)
    print('Padres con cuatro fechas mínimas comprobadas',len(datos))
    for i in range(4):
        print(i,sorted((j,x) for (k,j),x in vistos.items() if k==i))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    verificar(parser.parse_args().salida)
