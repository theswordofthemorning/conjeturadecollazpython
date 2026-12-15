"""Primer corte directo. Clase, racha s y demoras prescritas sin simular el infinito."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from control_bandas_fase3 import punto
from control_salida_ocho import escribir

AQUI = Path(__file__).resolve().parent
U = 288248217
W = 474728107
N = 2**29
SERIE = 'abc_espera29'


def trayectoria(n,h):
    w = 0
    for _ in range(h):
        paridad = n&1
        n = (3*n+1)//2 if paridad else n//2
        w += paridad
    return n,w


def firmas():
    # i=6 corresponde a W. El peso de la referencia en 29 es seis.
    x,w = trayectoria(W-1,29)
    c = (x+1)*N-W*3**w
    assert (x+1,w,c)==(648,6,1815560973)
    filas = []
    for i in range(30):
        z = W*pow(3,6-i,N)%N
        y,v = trayectoria(z-1,29)
        a = (y+1)*N-z*3**v
        d = v-i
        if d<0:
            razon = 'peso'
        elif a+N*2**d<=3**d*c:
            razon = 'distancia'
        elif d and a==3**d*c:
            razon = 'exceso'
        else:
            assert i in (5,6) and d==0 and a==c
            razon = 'derecha' if i==5 else 'centro'
        filas.append([i,z,v,a,d,razon])
    return filas


def inicial(r,s):
    assert s>=9 and 5<=r<589824
    x0,w = trayectoria(r,16)
    p = w+2
    d = s-9
    # T^16(r)+1+3^p*b=2^s*q, 3^d*q=U+N*t.
    modulo = 1<<(s+29)
    b = ((U<<s)-(x0+1)*3**d)*pow(3,-d-p,modulo)%modulo
    q,resto = divmod(x0+1+3**p*b,1<<s)
    t,falta = divmod(3**d*q-U,N)
    assert not resto and not falta and q%2 and t>=0
    return r+589824*b,589824*modulo,t,3**(d+p)


def comprobar(n,s,t):
    x,f = trayectoria(n,16)
    q = (x+1)>>s
    assert q%2 and x+1==q<<s and 3**(s-9)*q==U+N*t
    centro = 16+s+29
    A = 2567997+3**14*t
    a = (A&-A).bit_length()-1
    z = (A>>a)*3**a
    assert trayectoria(n,centro)==(3*A-1,f+s+6)
    sitio,peso = trayectoria(n,centro+a+2)
    casos = []
    for k,objetivo in ((8,A-1),(9,9*A-1)):
        if f==16:
            m,j = ((n+1)>>k)-1,16
        else:
            m,j = ((x+1)>>k)-1,0
        reloj = j+s-k+29
        assert 0<m<n and trayectoria(m,reloj)[0]==objetivo
        y,w = trayectoria(m,reloj+a+2)
        assert (sitio==y)==((z%4==3)==(k==8))
        if sitio==y:
            B = 3**(peso+2-w) << (reloj+a+2)
            M = 9 << (centro+a+2)
            assert w<=peso+2 and B<=M
            assert trayectoria(m+B,reloj+a+2)[0]==trayectoria(n+M,centro+a+2)[0]
            casos.append([k,m,reloj+a+2,B])
    assert len(casos)==1
    return [n,s,t,a,centro+a+2,sitio,*casos[0]]


def censar(salida):
    filas = firmas()
    print('Firmas',sorted(Counter(f[-1] for f in filas).items()))
    with (salida/'firmas_espera29_20261215.jsonl').open('w',encoding='utf-8') as f:
        for fila in filas:
            escribir(f,fila)
    padres = [json.loads(l)[0] for l in (AQUI/'vecinos_20261215.jsonl').read_text().splitlines()]
    assert len(set(padres))==len(padres)==6800
    for s in (9,109):
        hist = Counter()
        for r in padres:
            n,M,t,D = inicial(r,s)
            assert n%589824==r and n<M
            testigo = comprobar(n,s,t)
            hist[testigo[6]] += 1
        print('s, primeros representantes y nivel elegido',s,sorted(hist.items()))
    print('Demoras exactas de 0, 1, 2, 9, 29, 64 y 128. Ambos lados.')
    with (salida/'ejemplos_espera29_20261215.jsonl').open('w',encoding='utf-8') as f:
        for r in (27,32767,65535,589807):
            assert r in padres
            for s in (9,108,109,150):
                n,M,t,D = inicial(r,s)
                for a in (0,1,2,9,29,64,128):
                    for lado in (1,3):
                        m = 1<<(a+2)
                        b = ((lado<<a)*pow(3,-a,m)-2567997-3**14*t)*pow(3**14*D,-1,m)%m
                        caso = comprobar(n+M*b,s,t+D*b)
                        assert (caso[3],caso[6])==(a,8 if lado==3 else 9)
                        escribir(f,caso)
    with (salida/'clases_espera29_20261215.jsonl').open('w',encoding='utf-8') as f:
        for r in (27,65535):
            s = 109
            n,M,t,D = inicial(r,s)
            tiempos = []
            for b in range(512):
                caso = comprobar(n+M*b,s,t+D*b)
                tiempos.append(caso[3]+2)
            print('r, pendientes de F para L de 0 a 10')
            print(r,[sum(a>L for a in tiempos) for L in range(11)])
            for L in range(11):
                codigos = [2+int(a<=L) for a in tiempos]
                fila = punto(SERIE,r,L,range(512),codigos)
                fila['fecha'] = '2026-12-15'
                escribir(f,fila)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    censar(parser.parse_args().salida)
