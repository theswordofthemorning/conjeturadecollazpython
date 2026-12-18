"""Aporte neto de la racha de seis después del cruce fino y las inversas cortas."""
from argparse import ArgumentParser
from array import array
from fractions import Fraction
from pathlib import Path
import csv
import hashlib
import sys

from combinar30 import leer_coeficientes
from contraste30 import sitio, tres
from inversas import construye, decimal, limites
from racha6 import T0, X, ejemplo


Y = 2100565048834964


def ternario(ruta, evidencia):
    hh = (evidencia/"pesos24.sha256").read_text().split()[0]
    assert hashlib.sha256(ruta.read_bytes()).hexdigest()==hh
    pesos = array("I")
    pesos.frombytes(ruta.read_bytes())
    if sys.byteorder!="little":
        pesos.byteswap()
    assert pesos.itemsize==4 and len(pesos)==3**14 and sum(pesos)==221162348347
    base,izq,der = list(tres(0,16,14))[-1]
    centro,i,d = list(tres(T0%16384,30,14))[-1]
    assert centro==base and izq==(1<<3**14)-1 and der==i==d==0
    cubiertos = base.to_bytes((3**14+7)//8,"little")
    assert all(pesos[t]==0 for t in range(54,3**14,81) if (cubiertos[t//8]>>(t%8))%2)
    return sum(pesos[54::81])


def tabla(ruta,h,j,d,estados):
    bajo = limites(j)[j]
    f = {c:[0]*(j+1) for c in estados}
    vistos = set()
    with ruta.open() as archivo:
        lector = csv.reader(archivo)
        next(lector)
        for H,D,J,w,c,v in (map(int,r) for r in lector):
            assert (H,D,J)==(h,d,j) and 0<=v<=2**(h-j)
            assert (w,c) not in vistos and bajo<=w<=j
            f[c][w] = v
            vistos.add((w,c))
    assert len(vistos)==(j+1-bajo)*len(estados)
    return f


def retroceder(f,i,j,estados,destinos,barrera):
    for h in range(j,i,-1):
        g = {}
        for c in estados:
            a,b = destinos[c]
            k = barrera[c][h-1]
            g[c] = [0]*k+[v+u for v,u in zip(f[a][k:h],f[b][k+1:h+1])]
            assert len(g[c])==h
        f = g
    return f


def binario(h,directorio):
    m,estados,destinos,_,barrera = construye(128,6)
    for i in range(16,46):
        w,y = sitio(T0,i)
        assert w>=barrera[y%m][i]
    assert (w,y,y%m)==(29,Y,380)
    f = tabla(directorio/f"sufijos-{h}-6-45.csv",h,45,6,estados)
    if h==128:
        g = {c:[int(w>=barrera[c][128]) for w in range(129)] for c in estados}
        assert retroceder(g,45,128,estados,destinos,barrera)==f
    corta = retroceder(f,30,45,estados,destinos,barrera)
    antes = leer_coeficientes(directorio/f"coef-{h}-6.csv",h,6)
    assert all(corta[c][w]*2==valor[0] for (w,c),valor in antes.items())
    return f[380][29]


def serie(h, directorio, primero):
    m,estados,destinos,_,barrera = construye(128,6)
    with (directorio/f"serie6-{h}.csv").open() as f:
        filas = list(csv.reader(f))[1:]
    assert len(filas)==h-44
    if h==128:
        g = {c:[int(w>=barrera[c][128]) for w in range(129)] for c in estados}
    suma = 0
    for fecha,linea in zip(range(h,44,-1),filas):
        j,w,c,v = map(int,linea)
        z = ((X+1)*pow(3*365,j-44,m)-1)*pow(4,-1,m)%m
        assert (j,w,c)==(fecha,fecha-16,z) and 0<v<=2**(h-j)
        if j<=128:
            t,n,_,y = ejemplo(j-44,0)
            assert y%m==c and t%16384==T0%16384 and t%81==54
            for i in range(16,j+1):
                u,a = sitio(t,i)
                assert u>=barrera[a%m][i]
        if h==128:
            assert g[c][w]==v
            g = retroceder(g,j-1,j,estados,destinos,barrera)
        suma += v
    assert v==primero
    # El trozo infinito h'>h aporta exactamente una unidad de masa binaria.
    return suma+1


def comprobar(evidencia,directorio,salida,extendida):
    trits = ternario(directorio/"pesos24.bin",evidencia)
    assert trits==3367742802
    print("Clase t =", T0, "mod",2**29*81,"rama",T0%16384,"cifras",trits,"de",3**24)
    with (evidencia/"combinado24.csv").open() as f:
        datos = {(int(h),int(d)):Fraction(int(u),int(v))
                 for h,d,q,a,b,u,v,n in list(csv.reader(f))[1:] if q=="24"}
    with salida.open("w") as s, extendida.open("w") as otro:
        for f in (s,otro):
            print("H,D,trits,terminaciones,ganancia_num,ganancia_den,resto_num,resto_den",file=f)
        for h in (128,8192):
            v = binario(h,directorio)
            assert 0<v<2**(h-45)
            ganancia = Fraction(trits*v,2**(h-16)*3**24)
            resto = datos[h,6]-ganancia
            assert resto>0
            print(h,6,trits,v,ganancia.numerator,ganancia.denominator,resto.numerator,
                  resto.denominator,sep=",",file=s)
            print(h,"ganancia",decimal(ganancia),"fracción del pendiente",
                  decimal(ganancia/datos[h,6]),"queda",decimal(resto))
            u = serie(h,directorio,v)
            total = Fraction(trits*u,2**(h-16)*3**24)
            final = datos[h,6]-total
            assert 0<final<resto
            print(h,6,trits,u,total.numerator,total.denominator,final.numerator,
                  final.denominator,sep=",",file=otro)
            print(h,"serie completa",decimal(total),"fracción del pendiente",
                  decimal(total/datos[h,6]),"factor sobre 45",decimal(total/ganancia),
                  "queda",decimal(final))


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("evidencia","directorio","salida","extendida"):
        p.add_argument("--"+nombre, type=Path, required=True)
    comprobar(**vars(p.parse_args()))
