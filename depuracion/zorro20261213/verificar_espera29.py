"""Segundo control de Espera. Cálculo de la salida por cifras y suma del aditivo."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import sqlite3


def recorrer(x,k):
    # Coordenada aumentada. El incremento de cada par entra con su lugar binario.
    w = c = 0
    z = x+1
    for i in range(k):
        if z%2:
            c += 2**i
            z = (z+1)//2
        else:
            c *= 3
            w += 1
            z = 3*(z//2)
    assert 2**k*z == 3**w*(x+1)+c
    return z-1,w,c


def revisar_firmas(ruta):
    filas = [json.loads(l) for l in (ruta/'firmas_espera29_20261215.jsonl').read_text().splitlines()]
    assert len(filas)==30
    for i,(j,x,v,c,d,motivo) in enumerate(filas):
        assert i==j and 0<x<2**29 and (3**i*x-3**6*474728107)%2**29==0
        assert recorrer(x-1,29)[1:]==(v,c) and d==v-i
        if d<0:
            assert motivo=='peso'
            continue
        dif,resto = divmod(3**d*1815560973-c,2**29)
        assert not resto
        if i in (5,6):
            assert d==dif==0
        elif d and not dif:
            assert motivo=='exceso'
        else:
            # Las d entradas pares del tramo siguiente no pueden absorber el desfase.
            assert motivo=='distancia' and dif>2**d-1
    print('Verificadas las treinta firmas.')


def representante(r,s):
    x = recorrer(r,16)[0]+1
    salto = recorrer(r+589824,16)[0]+1-x
    n = r
    # Imponer X=0 en los s bits bajos y luego los 29 bits de 3^(s-9)*q.
    for i in range(s+29):
        actual = x if i<s else (x>>s)*3**(s-9)-288248217
        if actual & (1<<(i if i<s else i-s)):
            n += 589824<<i
            x += salto<<i
    assert n<(589824<<(s+29))
    return n


def natural(n,s):
    x = recorrer(n,16)[0]+1
    q = x>>s
    assert q%2 and x==q<<s and (3**(s-9)*q)%2**29==288248217
    h = 16+s+29
    y = recorrer(n,h)[0]+1
    assert y%3==0
    a = 0
    while not y%2:
        y //= 2
        a += 1
    # Se usa la orientación del centro tras la racha.
    k = 9 if 3**a*y%4==3 else 8
    if (n+1)%65536:
        m = (x>>k)-1
        j = s-k+29+a+2
    else:
        m = ((n+1)>>k)-1
        j = 16+s-k+29+a+2
    h += a+2
    assert 0<m<n
    sitio = recorrer(n,h)[0]
    assert sitio==recorrer(m,j)[0]
    assert recorrer(n,h-1)[0]!=recorrer(m,j-1)[0]
    t = (3**(s-9)*q)>>29
    return n,s,t,a,h,sitio,k,m,j


def revisar(ruta,pendientes,base):
    revisar_firmas(ruta)
    padres = json.loads(pendientes.read_text())
    assert len(set(padres))==6800
    for s,izq in ((9,3420),(109,3367)):
        conteo = Counter(natural(representante(r,s),s)[6] for r in padres)
        assert conteo=={8:izq,9:6800-izq}
        print('Revisión por cifras',s,sorted(conteo.items()))
    casos = [json.loads(l) for l in (ruta/'ejemplos_espera29_20261215.jsonl').read_text().splitlines()]
    assert len(casos)==224==len({(n%589824,s,a,k) for n,s,t,a,h,y,k,m,j,B in casos})
    for n,s,t,a,h,y,k,m,j,B in casos:
        assert n%589824 in padres and natural(n,s)==(n,s,t,a,h,y,k,m,j)
        assert 0<B<=9<<h and B%2**j==0
        for u in (1,3):
            assert recorrer(n+u*(9<<h),h)[0]==recorrer(m+B*u,j)[0]
    print('Ejemplos y sus levantamientos',len(casos))
    datos = [json.loads(l) for l in (ruta/'clases_espera29_20261215.jsonl').read_text().splitlines()]
    assert len(datos)==22
    marcas = {}
    for r in (27,65535):
        n = representante(r,109)
        tiempos = [natural(n+b*(589824<<138),109)[4]-154 for b in range(512)]
        for L in range(11):
            fila, = [p for p in datos if p['indice']==r and p['plazo']==L]
            assert not fila['ninguna'] and not fila['formula']
            assert fila['ambas']==[i for i,h in enumerate(tiempos) if h<=L]
            assert fila['copa']==[i for i,h in enumerate(tiempos) if h>L]
            assert len(fila['copa'])==2**(9-max(0,L-1))
            for i,t in enumerate(tiempos):
                marcas[r,L,i]=(int(t<=L),1)
    if base:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db:
            filas = db.execute("SELECT indice,plazo,resto,formula,copa FROM fase3clases WHERE serie='abc_espera29'")
            assert {(r,L,int(i)):(f,c) for r,L,i,f,c in filas}==marcas
    print('Decisiones cotejadas',len(marcas))


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--directorio',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    parser.add_argument('--base',type=Path)
    args = parser.parse_args()
    revisar(args.directorio,args.pendientes,args.base)
