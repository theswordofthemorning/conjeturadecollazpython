"""Calendario de adelantos de J=4 sobre J=1 y control sobre afirmaciones.db."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path
import sqlite3

from arbol_fase3 import hojas, leer
from control_bandas_fase3 import FECHA, punto
from control_coste import recuperar
from control_franjas import arista
from control_reinicios import paso

INICIO = 1989627


def calendario(hasta,techo):
    # Las potencias se comparan como enteros, sin usar logaritmos.
    p = 0
    fechas = []
    for i in range(22,hasta+1):
        while 1000*3**p<=1499<<i:
            p += 1
        if 1000000*3**p<=techo<<i:
            fechas.append(i)
    return fechas


def separar(hasta):
    # Verificar para todos los pesos los cortes por debajo del suelo
    # y de ambas ganancias. El coste máximo es 3n/(3n-i).
    base = 3*INICIO
    for a,b in ((1,1),(3,2),(27,16)):
        p = 0
        for i in range(1,hasta+1):
            while b*3**(p+1)<a<<i:
                p += 1
            assert base*b*3**p < (base-i)*a<<i, (a,b,i,p)
            if i>21:
                # Incluso el término aditivo de la visitante queda separado.
                assert (b*3**(p+1)-(a<<i))*INICIO>23<<i, (a,b,i,p)


def grafo(hasta):
    # Ida por palabras de paridades izquierdas. Vuelta por todas las
    # continuaciones a la primera fusión. Se detiene cada rama al fusionar.
    capas = [{(1,1,0):[]}]
    for i in range(hasta):
        sig = {}
        for (z,c,p),salidas in capas[-1].items():
            if (z,c)==(1,0):
                continue
            for a in (0,1):
                j,d = arista(z,c,a)
                r = p+a
                if not (0<=j<=4 and 0<=d<=28):
                    continue
                if 3**r>=2<<i and 3**(r+int(j==0))<=17<<i:
                    assert j==1 or d
                    sig.setdefault((j,d,r),[])
                    salidas.append((a,(j,d,r)))
        capas.append(sig)
    colas = [{} for _ in capas]
    for i in reversed(range(hasta+1)):
        for estado,salidas in capas[i].items():
            if estado[:2]==(1,0):
                colas[i][estado] = {i:(1,'')}
                continue
            cuentas = {}
            for a,hijo in salidas:
                for h,(n,w) in colas[i+1].get(hijo,{}).items():
                    # Hasta 256 interesa el censo por H. Después basta la primera fusión.
                    m,u = cuentas.get(h,(0,str(a)+w))
                    cuentas[h] = m+n,u
            if cuentas:
                colas[i][estado] = {h:f for h,f in cuentas.items() if h<=256 or h==min(cuentas)}
    return capas,colas


def recorrer(hasta):
    capas,colas = grafo(hasta)
    grupos = Counter()
    palabras = {}
    capa = {((1,1,0),1):(1,'')}
    maximos = {(1,1,0):(0,1)}
    for i in range(1,hasta+1):
        nuevos = {}
        for estado,(u,v) in maximos.items():
            for a,hijo in capas[i-1][estado]:
                if hijo not in colas[i]:
                    continue
                z,c,p = hijo
                b = (a+estado[1])%2
                U,V = nuevos.get(hijo,(0,0))
                U = max(U,3**a*u+(a<<(i-1)))
                V = max(V,3**b*v+(b<<(i-1)))
                assert max(3**p*INICIO+U,3**(p+1-z)*INICIO+V)<=17*INICIO<<(i-1), (i,z,c,p)
                nuevos[hijo] = U,V
        maximos = nuevos
        sig = {}
        for (estado,t),(n,w) in capa.items():
            for a,hijo in capas[i-1][estado]:
                if hijo not in colas[i]:
                    continue
                z,c,p = hijo
                r = (3**a*t+a)*41%81
                if i>21 and r%3==2 and 2*3**p<3<<i:
                    continue
                if i>21 and r%27==20 and 16*3**p<27<<i:
                    assert (z,c,r)==(0,11,47)
                    for h,(m,u) in colas[i][hijo].items():
                        grupos[i,h] += n*m
                        palabras.setdefault((i,h),w+str(a)+u)
                    continue
                clave = hijo,r
                m,u = sig.get(clave,(0,w+str(a)))
                sig[clave] = n+m,u
        capa = sig
    return grupos,palabras

def visita(n,x,i):
    # Probar todas las preimágenes, también las que pasan por múltiplos de tres.
    capa = [x]
    for j in range(1,min(4,i)+1):
        capa = [2*u for u in capa]+[(2*u-1)//3 for u in capa if u%3==2]
        if any(0<u<n for u in capa):
            return j
    return 5


def por_cifras(hasta):
    # Cálculo independiente. Un representante por par de pesos, diferencia
    # normalizada y residuo. Se añaden dígitos del origen, no paridades.
    def ampliar(i,p,q,x,y):
        for bit in (0,1):
            u,v = x+bit*3**p,y+bit*3**q
            a,b = p+u%2,q+v%2
            if 3**a<1<<i or 2*3**max(a,b)>17<<i:
                continue
            X,Y = paso(u),paso(v)
            c = 3**max(0,a-b)*Y-3**max(0,b-a)*X
            if (a==b and X==Y) or (-1<=a-b<=3 and 1<=c<=28):
                yield bit,a,b,c,X,Y

    grupos = Counter()
    capa = [(INICIO,14,13,4537745,1512583,1)]
    for i in range(22,hasta+1):
        sig = {}
        for r,p,q,x,y,n in capa:
            for bit,a,b,c,X,Y in ampliar(i,p,q,x,y):
                R = r+(bit<<(i-1))
                j = visita(R,X,i)
                if j<=4:
                    if j==4:
                        colas = [(a,b,X,Y,n)]
                        for k in range(i+1,min(i+41,hasta)+1):
                            mas = {}
                            for t,u,v,w,m in colas:
                                for _,e,f,d,U,V in ampliar(k,t,u,v,w):
                                    if not d:
                                        grupos[i,k] += m
                                    else:
                                        mas.setdefault((e,f,d),[e,f,U,V,0])[-1] += m
                            colas = mas.values()
                    continue
                if c:
                    sig.setdefault((a,b,c,X%81),[R,a,b,X,Y,0])[-1] += n
        capa = sig.values()
    return grupos


def comprobar(n,h,i):
    x,y,p,q = n,n+1,0,0
    cuatro = uno = 0
    for k in range(1,h+1):
        p += x%2
        q += y%2
        x,y = paso(x),paso(y)
        assert n<=x and 2*max(x,y)<=17*n
        assert (p==q and x==y)==(k==h)
        j = visita(n,x,k)
        if not cuatro and j<=4:
            assert k==i and j==4 and x%81==47 and y==3*x+11 and q==p+1
            assert 3*n<2*x and 1000000*x<=1512821*n
            cuatro = k
        if not uno and j==1:
            uno = k
    assert i==cuatro<uno
    return uno


def contrastar(base,grupos):
    # En el primer bloque la multiplicidad ya incluye todas las colas.
    # En el segundo, contar todos los caminos del árbol hasta cada hoja.
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db:
        datos = Counter()
        sql = """SELECT cuatro,indice,sum(cantidad) FROM fase3ramas
                 WHERE fecha=? AND cuatro<uno GROUP BY cuatro,indice"""
        for i,h,n in db.execute(sql,(FECHA,)):
            datos[i,h] = n
        sql = 'SELECT DISTINCT indice FROM fase3arbol WHERE fecha=? ORDER BY indice'
        for h, in db.execute(sql,(FECHA,)):
            for _,n,(_,_,_,_,uno,cuatro,_) in hojas(leer(db,FECHA,h)):
                if cuatro<uno:
                    datos[cuatro,h] += n
        assert datos=={k:n for k,n in grupos.items() if k[1]<=256}
        for (i,h),n in sorted(datos.items()):
            print('SQLite, fecha, H, clases con adelanto',i,h,n)


def generar(base,hasta,salida):
    assert 256<=hasta<=1100
    separar(hasta+41)
    gruesas = calendario(hasta,1522000)
    finas = calendario(hasta,1512821)
    grupos,palabras = recorrer(hasta+41)
    extremos = por_cifras(hasta+41)
    assert extremos=={k:n for k,n in grupos.items() if k[1]<=k[0]+41}
    assert sorted(extremos)==[(i,i+41) for i in finas]
    assert {i for i,h in grupos}==set(finas)
    contrastar(base,grupos)
    print('Descartadas al afinar la cota',sorted(set(gruesas)-set(finas)))
    sufijos = set()
    for (i,h),cuenta in sorted(extremos.items()):
        w = palabras[i,h]
        n = recuperar(w)
        uno = comprobar(n,h,i)
        assert uno==i+18 and w[i-12:i]=='010111011100'
        sufijos.add(w[i:])
        print('Fecha, H mínimo, clases, uno, ejemplo',i,h,cuenta,uno,n)
    assert len(sufijos)==1
    print('Sufijo de las realizaciones',sufijos.pop())
    fechas = list(range(22,hasta+1))
    cortes = {21,84,85,169,253,337,421,505,569,570,822,906,990,1055,1074,hasta}
    plazos = {84,hasta}
    for i in finas:
        plazos.update((i-1,i,i+3,i+17,i+18))
    with salida.open('w',encoding='utf-8') as archivo:
        def guardar(serie,k,xs,codigos):
            fila = punto('abc_cuarta_'+serie,hasta,k,xs,codigos)
            archivo.write(json.dumps(fila,separators=(',',':'))+'\n')
        for k in sorted(t for t in cortes if t<=hasta):
            guardar('criba',k,fechas,[(i<=k and i not in gruesas)+2*(i<=k and i not in finas)
                                      for i in fechas])
        for k in sorted(t for t in plazos if t<=hasta):
            guardar('demora',k,finas,[(i+18<=k)+2*(i<=k) for i in finas])


if __name__=='__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base',type=Path,required=True)
    lector.add_argument('--hasta',type=int,required=True)
    lector.add_argument('--salida',type=Path,required=True)
    opciones = lector.parse_args()
    generar(opciones.base,opciones.hasta,opciones.salida)
