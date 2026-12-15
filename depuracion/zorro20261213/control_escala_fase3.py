"""Cobertura acumulada de las primeras fusiones equilibradas hasta H=256."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from pathlib import Path
import json
import sqlite3

from control_bandas_fase3 import FECHA
from control_cinco_fase3 import por_clases
from control_franjas import arista
from control_picos import contar, piso
from control_reinicios import paso

M = 243
INICIO = 1989627


@lru_cache(None)
def ganancias(t):
    # Los primeros cinco niveles del árbol inverso sólo leen t módulo 3^5.
    capa = [(t,0)]
    m,b = 1,1
    lista = []
    for j in range(1,6):
        capa = [(2*u,a) for u,a in capa]+[((2*u-1)//3,a+1) for u,a in capa if u%3==2]
        v = 3**max(a for _,a in capa)
        if v*b>m<<j:
            m,b = v,1<<j
        if j in (1,4,5):
            lista.append((m,b))
    return lista


def red(h,n):
    @lru_cache(None)
    def hijos(i,z,c,p):
        if i>=h or (z,c)==(1,0):
            return []
        lista = []
        for a in (0,1):
            j,d = arista(z,c,a)
            r = p+a
            if not (0<=j<=4 and 0<=d<=28):
                continue
            if 3**r>=2<<i and 3**(r+int(j==0))<=17<<i:
                assert d or j==1
                lista.append((a,(i+1,j,d,r)))
        return lista

    @lru_cache(None)
    def sufijos(i,z,c,p):
        if (z,c)==(1,0):
            return int(i==h)
        return sum(sufijos(*v) for _,v in hijos(i,z,c,p))

    inicio = (0,1,1,0)
    assert sufijos(*inicio)==n
    # Cotas separadas de los numeradores, sobre todas las palabras viables.
    capa = {inicio:(0,1)}
    for i in range(h):
        sig = {}
        for estado,(u,v) in capa.items():
            for a,nuevo in hijos(*estado):
                if not sufijos(*nuevo):
                    continue
                _,z,c,p = nuevo
                b = (a+estado[2])%2
                q = p+1-z
                U,V = sig.get(nuevo,(0,0))
                U = max(U,3**a*u+(a<<i))
                V = max(V,3**b*v+(b<<i))
                assert max(3**p*INICIO+U,3**q*INICIO+V)<=17*INICIO<<i
                sig[nuevo] = U,V
        capa = sig

    nodos = {}

    def crear(f):
        return nodos.setdefault(f,len(nodos)+1)

    @lru_cache(None)
    def desde(e,t,d4,d5):
        i,z,c,p = e
        if i>21:
            g = [a<<i > b*3**p for a,b in ganancias(t)]
            if not d5 and g[2]:
                d5 = i
            if not d4 and g[1]:
                d4 = i
            if g[0]:
                assert d4 and d5
                return crear((i,0,0,sufijos(*e),i,d4,d5))
        rama = [0,0]
        for a,v in hijos(*e):
            if sufijos(*v):
                w = (3**a*t+a)*122%M
                rama[a] = desde(v,w,d4,d5)
        assert any(rama)
        return crear((i,*rama,0,0,0,0))

    r = (21,2,4,14)
    assert sufijos(*r)==n
    raiz = desde(r,4537745%M,0,0)
    assert raiz==len(nodos)
    return list(nodos)


def resumir(nodos):
    veces = Counter({len(nodos):1})
    grupos = Counter()
    for k in range(len(nodos),0,-1):
        _,a,b,n,u,v,w = nodos[k-1]
        assert veces[k]>0
        if n:
            grupos[u,v,w] += veces[k]*n
        else:
            for x in (a,b):
                if x:
                    veces[x] += veces[k]
    return grupos


def directo(hasta):
    # Enumeración independiente. Extender números físicos con la cifra
    # alta, sin usar arista, ni invertir desde el resto ternario.
    # Tras la primera visita de un paso sólo hace falta contar sufijos.
    def colas(i,p,q,x,y):
        if p==q and x==y:
            return ((i,1),)
        if i==hasta:
            return ()
        clave = i,p,q,3**max(0,p-q)*y-3**max(0,q-p)*x
        if not 0<=1+p-q<=4 or not 0<clave[-1]<=28:
            return ()
        if clave in conocidas:
            return conocidas[clave]
        cuenta = Counter()
        for b in (0,1):
            u,v = x+b*3**p,y+b*3**q
            a,d = p+u%2,q+v%2
            if 3**a>=2<<i and 3**max(a,d)<=17<<i:
                cuenta.update(dict(colas(i+1,a,d,paso(u),paso(v))))
        conocidas[clave] = tuple(cuenta.items())
        return conocidas[clave]

    conocidas = {}
    grupos = {}
    # Para poder comparar las dos decisiones a un mismo plazo se
    # mantienen las primeras fechas de cuatro y cinco en cada estado.
    capa = [(INICIO,4537745,1512583,14,13,0,0,1)]
    for i in range(21,hasta):
        sig = {}
        for r,x,y,p,q,d4,d5,num in capa:
            for b in (0,1):
                u,v = x+b*3**p,y+b*3**q
                a,d = p+u%2,q+v%2
                if not (3**a>=2<<i and 3**max(a,d)<=17<<i):
                    continue
                X,Y = paso(u),paso(v)
                col = colas(i+1,a,d,X,Y)
                if not col:
                    continue
                R = r+(b<<i)
                j = por_clases(i+1,R,X,a)
                f = d4 or (i+1 if j<=4 else 0)
                g = d5 or (i+1 if j<=5 else 0)
                if j==1:
                    for h,n in col:
                        grupos.setdefault(h,Counter())[i+1,f,g] += num*n
                else:
                    dist = 3**max(0,a-d)*Y-3**max(0,d-a)*X
                    clave = a,d,dist,X%M,f,g
                    fila = sig.setdefault(clave,[R,X,Y,a,d,f,g,0])
                    fila[-1] += num
        capa = list(sig.values())
    assert not capa
    return grupos


def generar(base,hasta,salida):
    piso(hasta)
    # Para cada posible i-j, separar la fuerza del factor 1 de ambos lados.
    for k in range(1,hasta+1):
        a = 1
        while a<1<<k:
            a *= 3
        assert (1001<<k)<=1000*a and 1001*(a//3)<=1000<<k
    assert 1001*hasta<3*INICIO and 32000<INICIO
    totales = contar(hasta)
    pares = directo(hasta)
    assert pares.keys()==totales.keys()
    filas = []
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db:
        for h,n in sorted(totales.items()):
            nodos = red(h,n)
            grupos = resumir(nodos)
            assert grupos==pares[h] and sum(grupos.values())==n
            plazos = [max(f[j] for f in grupos) for j in range(3)]
            anteriores = [sum(k for f,k in grupos.items() if f[j]==plazos[j]) for j in range(3)]
            print('H, clases, nodos, plazos 1/4/5, pendientes una fecha antes',
                  h,n,len(nodos),plazos,anteriores,flush=True)
            if h<=164:
                sql = """SELECT uno,cuatro,cinco,sum(cantidad) FROM fase3ramas
                         WHERE indice=? GROUP BY uno,cuatro,cinco"""
                assert grupos=={(a,b,c):k for a,b,c,k in db.execute(sql,(h,))}
                continue
            filas.append(dict(fecha=FECHA,indice=h,nodos=nodos))
    salida.write_text(''.join(json.dumps(f,separators=(',',':'))+'\n' for f in filas),encoding='utf-8')


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--base',type=Path,required=True)
    parser.add_argument('--hasta',type=int,choices=(172,191,210,229,248,256),required=True)
    parser.add_argument('--salida',type=Path,required=True)
    args = parser.parse_args()
    generar(args.base,args.hasta,args.salida)
