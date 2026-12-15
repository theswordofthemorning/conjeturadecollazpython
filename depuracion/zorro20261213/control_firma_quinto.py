"""Adelantos exclusivos del quinto paso. Se lee la población de afirmaciones.db."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
import json
from pathlib import Path
import sqlite3

from arbol_fase3 import leer
from control_bandas_fase3 import FECHA
from control_cinco_fase3 import por_clases
from control_reinicios import paso

INICIO = 1989627
M = 6561


def separacion(hasta):
    # Bajo el suelo, el cociente entre altura y pendiente no supera
    # (1+1/(3n))^i. Verificar el borde del corte 1013/500.
    p = 0
    for i in range(22,hasta+1):
        while 500*3**(p+1)<=1013<<i:
            p += 1
        assert 500*3**p*(3*INICIO+1)**i <= (1013<<i)*(3*INICIO)**i


def por_restos(db,h):
    # Agrupar las ramas de la base por su prefijo hasta la visita de cuatro.
    clases = Counter()
    sql = """SELECT resto,cuatro,cinco,cantidad FROM fase3ramas
             WHERE indice=? AND fecha=?"""
    for r,i,j,n in db.execute(sql,(h,FECHA)):
        clases[int(r)%(1<<i),i,j] += n
    nodos = [None]
    for (r,i,j),n in clases.items():
        k,x = 0,r
        for t in range(21):
            x = paso(x)
        for t in range(21,i):
            if nodos[k] is None:
                nodos[k] = [t,None,None,0,0,0,0]
            f = nodos[k]
            b = 1+x%2
            if f[b] is None:
                f[b] = len(nodos)
                nodos.append(None)
            k = f[b]
            x = paso(x)
        assert nodos[k] is None
        nodos[k] = [i,None,None,n,i,i,j]
    return [[i,len(nodos)-a if a else 0,len(nodos)-b if b else 0,n,u,v,w]
            for i,a,b,n,u,v,w in reversed(nodos)]


def proyectar(datos):
    # Todas las continuaciones del mismo prefijo dan la misma decisión
    # cuando la primera visita de cuatro ya ha ocurrido.
    resumen = [(0,0,0,0,0)]
    for i,a,b,n,_,cuatro,cinco in datos:
        if n:
            resumen.append((n,cuatro,cuatro,cinco,cinco))
        else:
            hijos = [resumen[k] for k in (a,b) if k]
            resumen.append((sum(v[0] for v in hijos),
                            min(v[1] for v in hijos),max(v[2] for v in hijos),
                            min(v[3] for v in hijos),max(v[4] for v in hijos)))
    nodos = {}

    @lru_cache(None)
    def desde(k,t,p,parcial,ambas):
        i,a,b = datos[k-1][:3]
        n,f,g,l,r = resumen[k]
        if i>21 and 500*3**p<=1013<<i:
            if not parcial and t==4070:
                parcial = i
            if not ambas and t in (4070,4232):
                ambas = i
        if i==f:
            assert f==g and l==r==(ambas or i)
            fila = (i,0,0,n,i,parcial or i,ambas or i)
        else:
            assert i<f and a+b
            hijos = []
            for bit,nodo in enumerate((a,b)):
                u = (3**bit*t+bit)*3281%M
                hijos.append(desde(nodo,u,p+bit,parcial,ambas) if nodo else 0)
            fila = (i,*hijos,0,0,0,0)
        return nodos.setdefault(fila,len(nodos)+1)

    assert desde(len(datos),4537745%M,14,0,0)==len(nodos)
    desde.cache_clear()
    return list(nodos)


def combinar(nodos):
    grupos = Counter()
    veces = [0]*(len(nodos)+1)
    veces[-1] = 1
    for k in range(len(nodos),0,-1):
        i,a,b,n,f,g,h = nodos[k-1]
        if n:
            grupos[f,g,h] += n*veces[k]
        else:
            for hijo in (a,b):
                if hijo:
                    veces[hijo] += veces[k]
    return grupos


def fisica(hasta):
    # Segundo recorrido. Añadir cada cifra alta sobre ambos sitios
    # físicos, probar las paridades de la visitante y contar los
    # sufijos de fusión desde la primera visita de cuatro.
    colas = {}

    def continuar(i,p,q,x,y):
        if p==q and x==y:
            return ((i,1),)
        if i==hasta:
            return ()
        c = 3**max(0,p-q)*y-3**max(0,q-p)*x
        if not 0<=1+p-q<=4 or not 1<=c<=28:
            return ()
        clave = i,p,q,c
        if clave not in colas:
            cuentas = Counter()
            for bit in (0,1):
                u,v = x+bit*3**p,y+bit*3**q
                a,b = p+u%2,q+v%2
                if 3**a>=2<<i and 3**max(a,b)<=17<<i:
                    cuentas.update(dict(continuar(i+1,a,b,paso(u),paso(v))))
            colas[clave] = tuple(cuentas.items())
        return colas[clave]

    grupos = {}
    capa = [(INICIO,4537745,1512583,14,13,0,0,1)]
    for i in range(22,hasta+1):
        sig = {}
        for r,x,y,p,q,g,j,n in capa:
            for bit in (0,1):
                u,v = x+bit*3**p,y+bit*3**q
                a,b = p+u%2,q+v%2
                if 3**a<1<<i or 2*3**max(a,b)>17<<i:
                    continue
                X,Y = paso(u),paso(v)
                continuaciones = continuar(i,a,b,X,Y)
                if not continuaciones:
                    continue
                R = r+(bit<<(i-1))
                minimo = por_clases(i,R,X,a)
                if minimo<=4:
                    for h,k in continuaciones:
                        grupos.setdefault(h,Counter())[i,g or i,j or i] += n*k
                    continue
                f = g or (i if X%M==4070 and 500*X<=1013*R else 0)
                d = j or (i if minimo==5 else 0)
                if d==i:
                    assert a==b and Y==X+6 and X%M in (4070,4232)
                    assert 500*X<=1013*R and 5*i<R
                    assert 32*(X//81)+7<R<=48*(X//81)+11
                c = 3**max(0,a-b)*Y-3**max(0,b-a)*X
                fila = sig.setdefault((a,b,c,X%M,f,d),[R,X,Y,a,b,f,d,0])
                fila[-1] += n
        capa = list(sig.values())
        if not capa:
            break
    assert not capa
    return grupos


def comprobar_filas():
    # En cada transición se enumeran las paridades binarias completas
    # de las visitantes, en vez de podar el árbol inverso de Lean.
    from fractions import Fraction
    from control_franjas import construir,hijos,tapado
    from control_capas import encerrar
    palabras = []
    for j in range(6):
        for w in range(1<<j):
            x,d,ultimo = w,1,None
            for _ in range(j):
                ultimo = x%2
                d *= 3**ultimo
                x = paso(x)
            palabras.append((j,x,d,(x<<j)-d*w,ultimo))
    tabla = construir()
    bandas = encerrar(5,15,8)
    candidatas = set()
    for (z,c,t),banda in bandas.items():
        for u,v,l,r,a in hijos(z,c,*banda):
            if tapado(tabla,u,v,l,r):
                continue
            w = (3**a*t+a)*3281%M
            admisibles = [(j,d,b,f) for j,y,d,b,f in palabras if (w-y)%d==0]
            piso = max([Fraction(l,500)]+[Fraction(d,1<<j) for j,d,b,f in admisibles if j<5])
            if piso>Fraction(r,500):
                continue
            for j,d,b,f in admisibles:
                if j==5 and a!=f and piso<Fraction(d*INICIO+b,32*INICIO):
                    candidatas.add((z,c,t,u,v,w,l,r,d,b))
    print('Candidatas para el quinto paso',sorted(candidatas))
    assert {f[5] for f in candidatas}=={4070,4232}
    assert not any(t in (4070,4232) for z,c,t in bandas)
    assert all((u,v)==(1,6) and r<=1013 for z,c,t,u,v,w,l,r,d,b in candidatas)


def generar(base,hasta,salida):
    comprobar_filas()
    separacion(hasta)
    contraste = fisica(hasta)
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db, salida.open('w',encoding='utf-8') as archivo:
        indices = [h for h, in db.execute("""SELECT indice FROM fase3ramas WHERE fecha=?
            UNION SELECT indice FROM fase3arbol WHERE fecha=? ORDER BY indice""",(FECHA,FECHA)) if h<=hasta]
        assert sorted(contraste)==indices
        for h in indices:
            datos = por_restos(db,h) if h<=164 else leer(db,FECHA,h)
            nodos = proyectar(datos)
            cuentas = combinar(nodos)
            assert cuentas==contraste[h]
            serie = 'abc_plazos_cinco' if h<=164 else 'abc_escala_cinco'
            sql = """SELECT plazo,total,formula,copa FROM fase3variaciones
                     WHERE fecha=? AND serie=? AND indice=?"""
            anteriores = db.execute(sql,(FECHA,serie,h)).fetchall()
            assert anteriores
            for k,n,u,v in anteriores:
                assert sum(cuentas.values())==n
                assert sum(c for (f,g,j),c in cuentas.items() if f<=k)==u
                assert sum(c for (f,g,j),c in cuentas.items() if j<=k)==v
            incidencias = Counter()
            for (f,g,j),c in cuentas.items():
                if j<g:
                    incidencias[j] += c
            print('H, clases, nodos, primeras de 4232, recogidas por 4070 antes de cuatro',
                  h,sum(cuentas.values()),len(nodos),dict(sorted(incidencias.items())),
                  sum(c for (f,g,j),c in cuentas.items() if j<g<f))
            archivo.write(json.dumps(dict(fecha=FECHA,indice=h,nodos=nodos),separators=(',',':'))+'\n')


if __name__=='__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base',type=Path,required=True)
    lector.add_argument('--hasta',type=int,required=True)
    lector.add_argument('--salida',type=Path,required=True)
    opciones = lector.parse_args()
    generar(opciones.base,opciones.hasta,opciones.salida)
