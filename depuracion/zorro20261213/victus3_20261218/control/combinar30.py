"""Cruza las catorce cifras del paso 30 con el reloj de pendientes."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path
import csv

from inversas import construye, decimal


def cargar(ruta):
    datos = defaultdict(list)
    with ruta.open() as f:
        filas = csv.reader(f)
        next(filas)
        for a, signo, w, q, *conteos in filas:
            v = list(map(int,conteos))
            assert len(v)==10 and sum(v[:5])==3**14 and sum(v[5:])==3791597
            assert len(datos[int(a)])==int(q)
            datos[int(a)].append((signo,int(w),*v[-5:]))
    assert len(datos)==1613 and all(len(v)==15 for v in datos.values())
    return datos


def leer_coeficientes(ruta,h,d):
    tabla = {}
    with ruta.open() as f:
        filas = csv.reader(f)
        next(filas)
        for i,k,w,c,s,t in (map(int,v) for v in filas):
            assert (i,k)==(h,d) and (w,c) not in tabla and 0<=t<=s<=2**(h-29)
            assert s%2==0
            tabla[w,c] = s,t,s-t
    assert len(tabla)==14*3**(max(1,d)-1)
    return tabla


def estado(a, d, barrera):
    y=574085+1594323*a
    w=11
    for j in range(16,31):
        if w<barrera[y%3**d][j]:
            return None
        if j==30:
            return w,y%3**max(1,d)
        w += y%2
        y = (3*y+1)//2 if y%2 else y//2


def cuenta_referencia(evidencia):
    r={}
    for nombre in ("inversas","inversas8192","inversas8192_mas"):
        with (evidencia/(nombre+".csv")).open() as f:
            filas=csv.reader(f)
            next(filas)
            for h,d,_,_,a,b in (map(int,fila) for fila in filas):
                r[h,d]=Fraction(a,b)
    return r


def comparar(tabla,h,d):
    # Segundo cálculo de todos los coeficientes, desde las dos decisiones posibles.
    # En este control no se limita la distancia respecto del peso máximo.
    modulo=3**max(1,d)
    residuos=[c for c in range(modulo) if c%3]
    _,_,_,_,barrera=construye(h,d)
    def piso(j,c):
        return barrera[c%3**d][j]
    def hijos(c):
        return c*pow(2,-1,modulo)%modulo,(3*c+1)*pow(2,-1,modulo)%modulo
    pares={c:hijos(c) for c in residuos}
    f={c: [(0,0)]*piso(h,c)+[(1,1)]*(h+1-piso(h,c)) for c in residuos}
    for j in range(h-1,29,-1):
        g={}
        for c in residuos:
            par,impar=pares[c]
            v=[(0,0)]*piso(j,c)
            for w in range(len(v),j+1):
                l,r=f[par][w]
                a,b=f[impar][w+1]
                if c%3==1:
                    v.append((a+b,l+r))
                else:
                    v.append((l+a,r+b))
            g[c]=v
        f=g
    for (w,c), (doble,izq,der) in tabla.items():
        assert f[c][w]==(izq,der) and doble==izq+der


def combinar(datos, directorio, evidencia, salida, casos, cotejar):
    ant=cuenta_referencia(evidencia)
    with salida.open("w",newline="") as f:
        cab=csv.writer(f,lineterminator="\n")
        cab.writerow(["h","d","q","anterior_num","anterior_den","nuevo_num","nuevo_den","ramas_con_ganancia"])
        for caso in casos:
            h,d=map(int,caso.split("/"))
            _,_,_,_,barrera=construye(30,d)
            tabla=leer_coeficientes(directorio/f"coef-{h}-{d}.csv",h,d)
            if h<=cotejar:
                comparar(tabla,h,d)
            denominador=2**(h-15)*3**14
            sumas=[0]*15
            cambios=Counter()
            if h==30 and d==0:
                print("Ganancia en la fecha 30, antes de decidir el lado a futuro")
                for q in range(15):
                    nuevas=[xx[q][2]+xx[q][3] for xx in datos.values()]
                    print("q",q,"clases con ambos o centro",sum(nuevas),"ramas",sum(x>0 for x in nuevas))
            for a, filas in datos.items():
                k=estado(a,d,barrera)
                if k is None:
                    continue
                doble,izq,der=tabla[k]
                anterior=None
                for q,(signo,w,centro,ambos,i,b,libre) in enumerate(filas):
                    assert w==k[0]
                    vivos=libre*doble+i*izq+b*der
                    if q==0:
                        antes=3791597*{"-":doble,"<":izq,">":der}[signo]
                        assert vivos==antes
                    assert anterior is None or vivos<=anterior
                    anterior=vivos
                    sumas[q]+=vivos
                    cambios[q]+=int(vivos<antes)
            previo=Fraction(sumas[0],denominador)
            if (h,d) in ant:
                assert previo==ant[h,d], (h,d,"falla referencia")
            nuevo=Fraction(sumas[-1],denominador)
            assert 0<nuevo<previo<1
            print("H",h,"D",d,"antes",decimal(previo),"ahora",decimal(nuevo),"ganancia relativa",
                  decimal(1-nuevo/previo),"ramas",cambios[14])
            for q in sorted(set([0,14] + [i for i in range(1,15) if sumas[i]!=sumas[i-1]])):
                actual=Fraction(sumas[q],denominador)
                cab.writerow([h,d,q,previo.numerator,previo.denominator,actual.numerator,actual.denominator,cambios[q]])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se necesitan los controles de assert")
    p=ArgumentParser()
    for nombre in ("cruce","directorio","evidencia","salida"):
        p.add_argument("--"+nombre,type=Path,required=True)
    p.add_argument("--casos",nargs="+",required=True)
    p.add_argument("--cotejar",type=int,required=True)
    a=p.parse_args()
    combinar(cargar(a.cruce),a.directorio,a.evidencia,a.salida,a.casos,a.cotejar)
