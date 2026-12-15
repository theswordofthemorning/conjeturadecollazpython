"""Contraste por recorridos efectivos de T y elevación del centro."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json
import sqlite3

import numpy as np

from verificar_salida_ocho import adelantar, controlar_vecinos


def recorridos(h):
    assert 1<=h<=21
    N = 1<<h
    W = np.arange(1,N,2,dtype=np.int64)
    Y = W-1
    U = np.zeros_like(W)
    for _ in range(h):
        paridad = Y&1
        U += paridad
        Y = Y//2+(Y+1)*paridad
    potencias = np.array([3**j for j in range(h+1)],dtype=np.int64)
    factor = potencias[U]
    f,l,r = (np.zeros_like(W) for _ in range(3))
    for k in range(1,h+1):
        # Variar el representante del centro hasta que sea divisible por 3^k.
        # Es suficiente leer las entradas donde algún peso puede coincidir.
        i = np.flatnonzero(U<=h-k)
        b = (W[i]*pow(3,-k,N))%N
        t = (3**k*b-W[i])//N
        # b<N y t<3^k. Los productos usados son <2^21·3^21 y ≤3^21.
        assert np.all(t>=0) and np.all(t<3**k)
        z = Y[i]+factor[i]*t
        c = z%3
        assert np.all(c!=0)
        visitante = Y[b//2]
        diferencia = U[b//2]-U[i]-k
        f[i] |= ((diferencia==0)&(visitante==z)).astype(np.int64)<<(k-1)
        l[i] |= ((diferencia==-1)&(3*visitante+c==z)).astype(np.int64)<<(k-1)
        r[i] |= ((diferencia==1)&(visitante==3*z+c)).astype(np.int64)<<(k-1)
    codigos = f+(l<<h)+(r<<(2*h))
    nombres,cuentas = np.unique(codigos,return_counts=True)
    hist = sorted([[int(a)%N,(int(a)//N)%N,int(a)//(N*N),int(b)]
                   for a,b in zip(nombres,cuentas)])
    casos = []
    for i in np.flatnonzero((l!=0)&(r!=0)):
        w = int(W[i])
        z = int(Y[i])
        u = int(U[i])
        casos.append([w,N*(z+1)-3**u*w,u,z%3,int(f[i]),int(l[i]),int(r[i])])
    return hist,casos,f,l,r


def conteo(ruta,padres):
    lineas = (ruta/'firmas_copa17_20261215.jsonl').read_text().splitlines()
    assert len(lineas)==21
    grupos = Counter(tuple(j for j,v in enumerate(visitas,1) if v)
                     for visitas in padres.values())
    observados = {}
    revisadas = 0
    for h,linea in enumerate(lineas,1):
        dato = json.loads(linea)
        hist,casos,F,L,R = recorridos(h)
        assert h==dato['h'] and hist==dato['firmas'] and casos==dato['ternas']
        for w,d,u,c,f,l,r in casos:
            if c!=2:
                continue
            revisadas += 1
            # Para el control de la demora un único centro contiene todos
            # los factores tres, incluso los de los últimos niveles.
            q = w*pow(3,-(h-u),1<<h)%(1<<h)
            W = q*3**(h-u)
            Z = adelantar(W-1,h)
            assert ((Z+1)<<h)-3**u*W==d and Z%3==2
            for k in range(1,h-u+1):
                y = W//3**k-1
                v = 0
                for _ in range(h):
                    v += y%2
                    y = adelantar(y,1)
                if v>u+k:
                    assert y+1>=3**(v-u-k)*(Z+1)
        votos = [0]*4
        for niveles,cantidad in grupos.items():
            disponibles = niveles+tuple(range(9,h+1))
            for f,l,r,tot in hist:
                puede = [any(m&(1<<(k-1)) for k in disponibles) for m in (f,l,r)]
                codigo = int(puede[0])+2*int(puede[1] and puede[2])
                votos[codigo] += tot*cantidad
        assert votos==dato['votos']
        if h==21:
            assert votos[1]+votos[3]==1486265934
        if h in (16,17):
            for w in (11111,33333):
                f,l,r = int(F[w//2]),int(L[w//2]),int(R[w//2])
                for padre,fila in padres.items():
                    m = sum(1<<j for j,v in enumerate(fila) if v)+2**h-256
                    observados[w,h,padre] = int(bool(f&m))+2*int(bool(l&m and r&m))
    assert revisadas==68
    print('Condición de espera comprobada para las 68 palabras C2.')
    print('21 plazos cotejados desde los residuos impares de W.')
    guardados = {}
    for linea in (ruta/'clases_copa17_20261215.jsonl').read_text().splitlines():
        fila = json.loads(linea)
        assert fila['serie']=='abc_copa17' and fila['total']==6800
        for codigo,nombre in enumerate(('ninguna','formula','copa','ambas')):
            for padre in fila[nombre]:
                clave = fila['indice'],fila['plazo'],padre
                assert clave not in guardados
                guardados[clave] = codigo
    assert observados==guardados and len(observados)==27200
    print('Dos restos y dos plazos, 27200 votos por padre verificados.')
    return observados


def bloques(padres):
    for E in (1,4,17,64):
        s = 4*E+17
        mod = 1<<(s+4*E)
        for r in padres:
            x = adelantar(r,16)+1
            paso = adelantar(r+589824,16)+1-x
            residuo = -27*pow(11*3**s,-1,1<<(4*E))
            t = ((residuo<<s)-x)*pow(paso,-1,mod)%mod
            n = r+589824*t
            q,resto = divmod(adelantar(n,16)+1,1<<s)
            assert not resto and q%2==1
            W = 3**s*q
            assert (11*W+27)%(1<<(4*E))==0
            y = W-1
            for _ in range(E):
                assert y%16==14
                y = adelantar(y,4)
            d = (1<<(4*E))*(y+1)-3**(3*E)*W
            assert 11*d+27*16**E==27*27**E and d<3**(3*E+1)
    n,m = 24954998095963,22484858437631
    assert adelantar(n,43)==adelantar(m,27)==425826708357272807
    assert adelantar(n,41)%4==0 and n%589824==91 in padres
    print('Bloques de 1, 4, 17 y 64 repeticiones en 6800 padres y borde A=3.')


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directorio',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    parser.add_argument('--base',type=Path)
    args = parser.parse_args()
    padres = controlar_vecinos(args.directorio,args.pendientes)
    datos = conteo(args.directorio,padres)
    bloques(padres)
    if args.base:
        with sqlite3.connect(args.base.resolve().as_uri()+'?mode=ro',uri=True) as db:
            filas = db.execute("""SELECT indice,plazo,CAST(resto AS INTEGER),formula+2*copa
                               FROM fase3clases WHERE serie='abc_copa17'""").fetchall()
            assert len(filas)==len(datos)
            assert {(w,h,n):v for w,h,n,v in filas}==datos
            print('SQLite verificado.')
