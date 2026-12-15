"""Visita física, visita de prefijo y efecto de permitir j>i."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
from pathlib import Path
import json
import sqlite3

from control_bandas_fase3 import punto, FECHA
from control_cinco_fase3 import tabla
from control_reinicios import paso

INICIO = 1989627


def mejora(i,r,x,p):
    # Tras j inversiones los candidatos de la clase tienen la forma
    # m + (2^j 3^q)t. Hasta cinco impares, p≥14 deja el residuo fijo.
    actual = [(x,p)]
    alguna = todas = 6
    for j in range(1,6):
        prox = []
        for u,q in actual:
            prox.append((2*u,q))
            if u%3==2:
                prox.append(((2*u-1)//3,q-1))
        for m,q in prox:
            assert m>0
            b = 3**q << j
            if m<r or b<1<<i:
                alguna = min(alguna,j)
                if m<r and b<=1<<i:
                    todas = min(todas,j)
        actual = prox
    return alguna,todas


@lru_cache(None)
def clases():
    return [(j,a,3**a,tabla(j)) for j in range(1,16) for a in range(1,j+1)
            if 3**a>1<<j]


def por_paridades(i,r,x,p):
    # Desde 21, p≥14. Si 3^a≤2^j, se tiene 3^a+1≤2^j.
    # El numerador constante C de cada palabra satisface C/2^j≤(3/2)^j−1.
    # En la lista excluida se verifica C≤(2^j−3^a)*INICIO por separado.
    assert p>=14 and x>=r>=INICIO
    for j,a,f,datos in clases():
        if a>p:
            # El único caso con más impares es la palabra de 15 unos.
            assert j==a==15 and (x+1)%3**p!=0
            continue
        t,w = divmod(x,f)
        offsets = datos.get((a,w))
        if offsets:
            m = (t<<j)+offsets[0]
            assert m>0
            if m<r or 3**(p-a)<<j < 1<<i:
                return j
    return 16


@lru_cache(None)
def revisar(i,r):
    if i==21:
        assert r==INICIO
        return 4537745,14,(999,)*13
    v,p,f = revisar(i-1,r%(1<<(i-1)))
    c = v+(r>>(i-1))*3**p
    x,p = paso(c),p+c%2
    a,b = mejora(i,r,x,p)
    y = tuple(min(F,i if j<=J else 999) for F,J,j in zip(f,(1,3,4,5)*2,(a,)*4+(b,)*4))
    j = por_paridades(i,r,x,p)
    z = tuple(min(F,i if j<=J else 999) for F,J in zip(f[8:],(1,3,4,5,15)))
    return x,p,y+z


def comprobar(db,salida):
    for j in range(1,16):
        for a,C in palabras(j):
            if 3**a<=1<<j:
                assert C<=((1<<j)-3**a)*INICIO
    lotes = defaultdict(list)
    cuenta = Counter()
    filas = {}
    sql = """SELECT indice,resto,cantidad,uno,tres,cuatro,cinco
             FROM fase3ramas ORDER BY indice,length(resto),resto"""
    for h,t,c,u,v,w,z in db.execute(sql):
        r = int(t)
        _,_,f = revisar(u,r)
        assert f[4:8]==(u,v,w,z) and f[:4]==f[4:8]==f[8:12] and f[11]==f[12]
        lotes[h,f[8:]].append(t)
        cuenta[h] += c
        filas.setdefault(h,[]).append([t,*f[:4]])
    print('Fechas iguales en los prefijos y sus levantamientos',revisar.cache_info().misses)
    print('H y clases por H',sorted(cuenta.items()))
    assert sorted(cuenta)==[80,88,107,126,145,164]
    filas_json = [dict(fecha=FECHA,indice=h,fisicas=f,restos=lotes[h,f]) for h,f in sorted(lotes)]
    salida.write_text(''.join(json.dumps(f,separators=(',',':'))+'\n' for f in filas_json),
                      encoding='utf-8')
    revisar.cache_clear()
    return filas


@lru_cache(None)
def palabras(j):
    # Cada par da 2^j T^j(u)=3^a u+C para un u módulo 2^j.
    pares = []
    for r in range(1<<j):
        v,a = r,0
        for _ in range(j):
            a += v%2
            v = paso(v)
        pares.append((a,(v<<j)-r*3**a))
    return pares


def tempranas(J,d):
    # Para todos los n=INICIO mod 2^21, desde el mínimo. Se trabaja
    # primero en 3^J, se comprueba el período antes de acortar.
    m = 3**J
    fechas = bytearray([66])*m
    x,p = INICIO,0
    for i in range(5):
        if i in (0,1,4):
            U = (x<<i)-3**p*INICIO
            for j in range(i+1,J+1):
                for a,C in palabras(j):
                    # 3^a u = A n + b. Si da un entero, el factor
                    # impar fuerza la clase binaria de la palabra.
                    A = 3**p << (j-i)
                    b = (U<<(j-i))-C
                    D = 3**a-A
                    assert A*INICIO+b>0 and D!=0
                    if D*INICIO<=b:
                        assert D<0
                        continue
                    assert D>0 and a>p
                    if b%3**p:
                        continue
                    salto = 3**(a-p)
                    t = (-(b//3**p)*pow(2**(j-i),-1,salto))%salto
                    for k in range(t,m,salto):
                        if fechas[k]>i:
                            fechas[k] = i
        p += x%2
        x = paso(x)
    assert fechas==fechas[:3**d]*3**(J-d)
    assert fechas[:3**d]!=fechas[:3**(d-1)]*3
    return fechas[:3**d]


def por_inversas(n,J):
    x = n
    for i in range(5):
        if i in (0,1,4):
            capa = [x]
            for _ in range(J):
                capa = [2*u for u in capa]+[(2*u-1)//3 for u in capa if u%3==2]
                if min(capa)<n:
                    return i
        x = paso(x)
    return 66


def generar(base,salida,ramas):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro',uri=True) as db:
        fisicas = comprobar(db,ramas)
        rs = [int(t)%(1<<107) for t, in db.execute("""SELECT resto FROM fase3clases
              WHERE serie='abc_optimo' AND indice=107 AND plazo=65""")]
    assert len(rs)==8
    r = min(rs)
    assert [str(r%(1<<66)),66,66,66,66] in fisicas[107]
    print('Clase levantada en H=107',r)
    lote = []
    for nombre,s,J,d in [('tres',1,3,2),('doce',5,12,7),('quince',5,15,9)]:
        t1 = tempranas(s,1 if s==1 else 2)
        t2 = tempranas(J,d)
        xs = range(3**d)
        datos = []
        for t in xs:
            n = r+(t<<107)
            a,b = t1[n%len(t1)],t2[n%len(t2)]
            assert b<=a and a==por_inversas(n,s) and b==por_inversas(n,J)
            datos.append((a,b))
        print('J, módulo, pares de primeras fechas',J,len(xs),sorted(Counter(datos).items()))
        for k in ((0,65,66) if s==1 else (0,1,4,65,66)):
            codigos = [int(a<=k)+2*(b<=k) for a,b in datos]
            lote.append(punto('abc_libre_'+nombre,107,k,xs,codigos))
    salida.write_text(''.join(json.dumps(f,separators=(',',':'))+'\n' for f in lote),encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--base',type=Path,required=True)
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--ramas',type=Path,required=True)
    args = parser.parse_args()
    generar(args.base,args.salida,args.ramas)
