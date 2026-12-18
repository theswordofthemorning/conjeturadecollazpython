"""Compara la propagación desde el paso 30 con los sufijos en 16 y 30.

T atajado. Medida natural del parámetro t del padre. Los valores de
la transferencia llevan un factor 2 por la decisión después de H.
"""
from argparse import ArgumentParser
from collections import Counter
import csv
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from contraste30 import sitio
from inversas import construye, decimal, mejor
from padres import estado
from racha6 import X, T0, ejemplo
from sufijos6 import retroceder, tabla


def filas(archivo):
    with archivo.open() as entrada:
        datos = csv.reader(entrada)
        next(datos)
        yield from (tuple(map(int, fila)) for fila in datos)


def cargar(directorio, h, d, j):
    archivo = directorio / f"laterales-{h}-{d}-{j}.csv"
    t = {}
    for w, c, i, r in filas(archivo):
        assert (w,c) not in t and 0 <= c < 3**d and c%3
        assert 0 <= i <= 2**(h-j) and 0 <= r <= 2**(h-j)
        assert (11<=w<=16) if j==16 else (19<=w<=25)
        t[w,c] = i,r
    assert len(t)==(6 if j==16 else 7)*2*3**(d-1)
    return t


@lru_cache(None)
def precios(d):
    # Se buscan las mejores preimágenes por bloques y se comparan
    # fracciones. El código GMP de retroceso enumera palabras binarias.
    resultado = {}
    for c in range(3**d):
        if c%3:
            p = mejor(c,d)[0]
            iz = 3*mejor(c//3,d-1)[0]
            de = mejor(3*c+c%3,d+1)[0]/3
            resultado[c] = max(p,iz),max(p,de)
    return resultado


def contrastar(h, d, cortes, serie):
    precios_d = precios(d)
    m = 3**d
    hijos = {c:(c*pow(2,-1,m)%m,(3*c+1)*pow(2,-1,m)%m) for c in precios_d}
    for j in range(h,15,-1):
        g = {}
        for c,(p,q) in precios_d.items():
            v = []
            x,y = hijos[c]
            a = p*2**j
            b = q*2**j
            # Para no repetir comparaciones de fracciones en la cola alta.
            bajo = 0 if j==0 else (2**j).bit_length()*3//5
            while 3**bajo < min(a,b):
                bajo += 1
            assert bajo==0 or 3**(bajo-1)<min(a,b)
            v.extend([(0,0)]*bajo)
            izquierda = derecha = bajo
            while 3**izquierda < a:
                izquierda += 1
            while 3**derecha < b:
                derecha += 1
            for w in range(bajo,j+1):
                if j==h:
                    i,r = 1,1
                else:
                    u,l = f[x][w]
                    z,t = f[y][w+1]
                    i,r = (u+l,z+t) if c%3==1 else (u+z,l+t)
                v.append((i if w>=izquierda else 0, r if w>=derecha else 0))
            g[c] = v
        f = g
        if j in cortes:
            assert all(f[c][w]==valor for (w,c),valor in cortes[j].items())
        if j in serie:
            w,c,s = serie[j]
            assert sum(f[c][w])==s


def piloto(evidencia):
    t = {}
    for a,w,ce,dob,i,r,v in filas(evidencia/"proyeccion24.csv"):
        assert a not in t and 0<=a<2**14 and ce+dob+i+r+v==221162348347
        peso,y = sitio(a,30)
        assert peso==w and y%3
        t[a] = w,y,v+r,v+i
    assert len(t)==1613
    # La salida de 27 ya está incluida en las máscaras antiguas.
    for k in (2,6,7):
        assert 22+2048*k not in t
    for k in (1,5):
        assert t[22+2048*k][2]==0
    return t


def prefijo(datos, d):
    # De los dos signos terminales posibles, ninguno con masa positiva
    # trae marcas de pasos anteriores que hagan falta en el vector inicial.
    p = precios(d)
    for a,(_,_,i,r) in datos.items():
        for signo, masa in enumerate((i,r)):
            if not masa:
                continue
            for j in range(30,15,-1):
                w,x = sitio(a,j)
                if j<30 and x%3==1:
                    signo = x%2
                assert 3**w >= 2**j*p[x%3**d][signo]


def sumar(datos, coef, d):
    n = 0
    for w,y,i,r in datos.values():
        iz,de = coef[w,y%3**d]
        n += i*iz+r*de
    return n


def racha(directorio,h):
    res = {}
    p = precios(6)
    for j,w,c,s in filas(directorio/f"banda-{h}.csv"):
        z = ((X+1)*pow(3*365,j-44,729)-1)*pow(4,-1,729)%729
        assert j==h-len(res) and (w,c)==(j-16,z) and 0<s<=2**(h-j+1)
        if j<=128:
            t,n,_,y = ejemplo(j-44,0)
            assert y%729==c and t%16384==T0%16384 and t%81==54
            for u in range(30,j):
                w0,x = sitio(t,u)
                assert 3**w0 >= 2**u*max(p[x%729])
        res[j] = (w,c,s)
    assert len(res)==max(0,h-44)
    assert max(max(v) for v in p.values()) == Fraction(729,32) < Fraction(3**112,2**128)
    return res


def todos(directorio, padres, h, fp, salida):
    # Los mismos 6800 valores iniciales con y sin laterales, sin usar
    # las dos máscaras específicas del piloto.
    m,estados,destinos,_,barrera = construye(45,6)
    f = tabla(directorio/f"sufijos-{h}-6-45.csv",h,45,6,estados)
    viejos = retroceder(f,16,45,estados,destinos,barrera)
    resultados = []
    clases = Counter()
    for a in padres:
        w,y = estado(a)
        c = y%m
        clases[w,c] += 1
        previo = 2*viejos[c][w]
        nuevo = sum(fp[w,c])
        assert 0 < nuevo <= previo
        resultados.append((a,previo,nuevo))
    x = sum(u for _,u,_ in resultados)
    y = sum(v for _,_,v in resultados)
    ini = min(v for _,_,v in resultados)
    fin = max(v for _,_,v in resultados)
    orden = [a for a,_,v in resultados if v==ini]
    ultimos = [a for a,_,v in resultados if v==fin]
    mejores = sum(u>v for _,u,v in resultados)
    print("Sin máscaras H",h,"D 6","estados",len(clases),"mejoran",mejores,"de",len(padres))
    print("Media centro",decimal(Fraction(x,len(padres)*2**(h-15))),"con lados",
          decimal(Fraction(y,len(padres)*2**(h-15))),"ganancia relativa",decimal(1-Fraction(y,x)))
    for valor,lista in ((ini,orden),(fin,ultimos)):
        print("Extremo",decimal(Fraction(valor,2**(h-15))),"cantidad",len(lista),"primero",lista[0],
              "piloto",212383 in lista)
    print("Piloto sin máscaras",decimal(Fraction(sum(fp[11,362]),2**(h-15))))
    print(h,6,x,y,ini,fin,len(orden),orden[0],len(ultimos),ultimos[0],mejores,sep=",",file=salida)


def controlar(directorio, evidencia, archivo, casos, marcha, salida, extremos):
    with marcha.open() as f:
        adelante = {}
        for h,d,v in (map(int,linea) for linea in csv.reader(f)):
            assert (h,d) not in adelante
            adelante[h,d] = v
    assert casos==list(adelante)
    padres = [int(r.split()[0]) for r in archivo.read_text().splitlines()]
    assert len(padres)==6800 and padres==sorted(set(padres)) and padres[2452]==212383
    datos = piloto(evidencia)
    anteriores = {(h,d):Fraction(u,v) for h,d,q,a,b,u,v,n in filas(evidencia/"combinado24.csv") if q==24}
    series = {}
    for h,d,w,b,gn,gd,rn,rd in filas(evidencia/"serie6.csv"):
        assert w==3367742802 and d==6
        series[h] = Fraction(rn,rd)
        assert anteriores[h,d]-series[h]==Fraction(gn,gd)
    for d in sorted(set(d for h,d in casos)):
        prefijo(datos,d)
    with salida.open("w") as f, extremos.open("w") as g:
        print("H,D,denominador,doble,ganancia_serie,final",file=f)
        print("H,D,centros,laterales,minimo,maximo,n_min,primero_min,n_max,primero_max,mejores",file=g)
        for h,d in casos:
            cortes = {j:cargar(directorio,h,d,j) for j in (16,30)}
            serie = racha(directorio,h) if d==6 else {}
            if h<=128:
                contrastar(h,d,cortes,serie)
            n = sumar(datos,cortes[30],d)
            assert n==adelante[h,d]
            den = (1<<(h-15))*3**24
            antes = anteriores[(h,d) if h>30 else (30,0)]
            nuevo = Fraction(n,den)
            assert 0<nuevo<=antes
            print("H",h,"D",d,"antes",decimal(antes),"ahora",decimal(nuevo),"mejora",decimal(1-nuevo/antes))
            descuento = 0
            if serie:
                # En la cola infinita h>H sumamos dos medias unidades.
                descuento = 3367742802*(sum(t[2] for t in serie.values())+2)
                final = Fraction(n-descuento,den)
                assert 0<final<nuevo
                print("Serie de seis",decimal(nuevo-final),"queda",decimal(final))
                if h in series:
                    assert final<series[h] and nuevo-final<=antes-series[h]
                    print("Ganancia relativa con serie en ambas cribas",decimal(1-final/series[h]))
                    todos(directorio,padres,h,cortes[16],g)
            print(h,d,den,n,descuento,n-descuento,sep=",",file=f)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Se necesita assert")
    p = ArgumentParser(description=__doc__)
    for campo in ("directorio","evidencia","archivo","marcha","salida","extremos"):
        p.add_argument("--"+campo,type=Path,required=True)
    p.add_argument("--casos",nargs="+",required=True)
    a = p.parse_args()
    a.casos = [tuple(map(int,s.split("/"))) for s in a.casos]
    controlar(**vars(a))
