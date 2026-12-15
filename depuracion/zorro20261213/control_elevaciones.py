"""Gatas y Ratón. Levantar la clase de primera fusión de 0 a dos veces."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import FECHA
from control_reinicios import paso


def revisar_cortas():
    # Comprobar la cota del coste sin aritmética de intervalos.
    for j in range(6):
        for w in range(32):
            y,d = w,1
            for _ in range(j):
                d *= 3**(y%2)
                y = paso(y)
            assert d<1<<j or y<<j<d*(w+2)
    x = 1989627
    for _ in range(21):
        x = paso(x)
    assert x<<21 >= 3**14*(1989627+1)


def clase(r,i):
    # Las cuatro paridades finales de la izquierda son 1,1,0,1.
    x,a = r,1
    for _ in range(i):
        a *= 3**(x%2)
        x = paso(x)
    assert x%3==2 and a%3==0
    m,b = (2*x-1)//3,2*(a//3)
    candidatas = []
    for t in range(16):
        u = x+a*t
        for paridad in (1,1,0,1):
            if u%2!=paridad:
                break
            u = paso(u)
        else:
            candidatas.append(t)
    t, = candidatas
    return t,m,b


def fisica(n,h):
    # Segundo cálculo, sin las paridades finales ni la fórmula de prefijo.
    x,y,p,q = n,n+1,0,0
    visita = None
    for k in range(h+1):
        assert x>=n and 2*max(x,y)<=17*n
        assert (x==y and p==q)==(k==h)
        if k and x%3==2 and 0<(2*x-1)//3<n and visita is None:
            visita = k,(2*x-1)//3
        p,q = p+x%2,q+y%2
        x,y = (x+int(x%2)*(2*x+1))//2,(y+int(y%2)*(2*y+1))//2
    return visita


def comparar(r,h):
    i = h-4
    B = 1<<i
    t,m,b = clase(r,i)
    n = r+B*t
    assert 0<r<B and 0<m and 3*m<3*r+i and 0<b<=B-10
    assert (B-b)//2%8 in (5,7)
    inicio = 0 if m<r else 1+(m-r)//(B-b)
    assert inicio<=(i+29)//30
    cortes = [None]*4
    for s in range(3):
        u = t+16*s
        origen = n+(s<<h)
        assert fisica(origen,h)==(i,m+b*u)
        aciertos = (i<=6*u,i<=30*u,i<=3*(B-b)*u,inicio<=u)
        assert list(aciertos)==sorted(aciertos)
        assert aciertos[-1]==(m+b*u<origen)
        for k,si in enumerate(aciertos):
            if si and cortes[k] is None:
                cortes[k] = s
    assert None not in cortes
    return n,cortes,inicio


def generar(base,indices,salida):
    revisar_cortas()
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db, salida.open('w',encoding='utf-8') as archivo:
        for h in indices:
            filas = []
            umbrales = Counter()
            sql = """SELECT resto,cantidad,uno,f1 FROM fase3ramas
                     WHERE fecha=? AND indice=? AND uno=indice-4"""
            for r,c,i,d in db.execute(sql,(FECHA,h)):
                assert c==1 and i==d
                n,cortes,inicio = comparar(int(r),h)
                filas.append([str(n),*cortes])
                umbrales[inicio] += 1
            assert filas
            filas.sort(key=lambda f:int(f[0]))
            registro = dict(fecha=FECHA,indice=h,clases=filas)
            archivo.write(json.dumps(registro,separators=(',',':'))+'\n')
            print('H, clases, umbrales de t',h,len(filas),dict(umbrales))
            print('Cuatro cifras altas, frecuencias',
                  sorted(Counter(int(f[0])>>(h-4) for f in filas).items()))
            for s in range(3):
                print('Elevación, preguntas con 6, 30, salto y umbral',s,
                      [sum(f[k]>s for f in filas) for k in range(1,5)])


if __name__=='__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base',type=Path,required=True)
    lector.add_argument('--indices',type=int,nargs='+',required=True)
    lector.add_argument('--salida',type=Path,required=True)
    opciones = lector.parse_args()
    generar(opciones.base,opciones.indices,opciones.salida)
