"""Comparación para todo reloj posterior. Deja fija la regla binaria de DIEZ_PADRES."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
from fractions import Fraction
from functools import lru_cache
from pathlib import Path
from cola_exceso import inicios, posterior, preparacion
from inversas import decimal


def umbral(q):
    return (3**(q+2)).bit_length()-1


def perfil(archivo):
    pesos={}
    with archivo.open() as f:
        for linea in f:
            v=linea.split()
            if len(v)==14 and v[0].isdigit():
                a,_,c,d,i,r,h,dif=map(int,v[:8])
                assert c+d+i+r+h==16384 and a%9==1
                pesos[a]=2*h+i+r
    assert Counter(pesos.values())=={2796:1,3006:8,3005:1}
    return pesos


def raices(a,limite):
    lista,r=inicios(a,limite)
    # En la misma coordenada n módulo 3^(q+2).
    claves={(l,9*x-(a<<l)) for l,x in lista}
    assert all(((1<<l)+u)%9==0 for l,u in claves)
    return claves,r


@lru_cache(None)
def sufijos(p):
    # Tras el prefijo el valor físico U recorre uniformemente Z/3^b.
    b=len(p)-1
    modulos=[3**i for i in range(b+1)]
    inv=[pow(2,-i,modulos[-1]) for i in range(p[-1]+1)]
    ant=[set() for _ in range(b)]
    ultimos=[]
    def buscar(j,d,u):
        if d<=p[j]:
            if j<b:
                ant[j].add(u%modulos[j])
            else:
                assert d==p[b]
                ultimos.append(u%modulos[b])
            return
        for k in range(d+1,p[-1]-(b-j)+2):
            buscar(j+1,k,u+modulos[j]*inv[k])

    buscar(0,0,0)
    vivos=set(ultimos)
    for j,s in enumerate(ant):
        if s:
            vivos={u for u in vivos if u%modulos[j] not in s}
    return len(vivos),len(ultimos)


def cortar(estados,primeros,b,p,hasta):
    actual=estados
    ajuste=Counter()
    for q in range(b+p,hasta+1):
        # El salto de 2 es necesario para cruzar en el último impar.
        palabras=0
        if umbral(q)-umbral(q-1)==2:
            for l in range(umbral(q-p)+1,umbral(q)-p+1):
                if actual[l]:
                    patron=tuple(umbral(q-p+j)-l for j in range(p+1))
                    m,n=sufijos(patron)
                    ajuste[q]+=m*actual[l]
                    palabras+=n*actual[l]
        assert palabras==primeros[q] and ajuste[q]<=palabras
        siguientes=Counter()
        suma=0
        for l in range(umbral(q-p)+1,umbral(hasta)+1):
            if l>umbral(q-p+1):
                siguientes[l]=suma
            suma+=actual[l]
        actual=siguientes
    return ajuste


def mas_tarde(a,excluir,datos,b,p,limite,hasta,plazo):
    tope=max(datos)
    assert b+p<=tope and umbral(hasta)<plazo and limite>=umbral(tope)-tope
    n,estados,resto=preparacion(a,b,limite,excluir)
    assert n+datos[b][0]==3**b
    primeros=Counter()
    for l,v in estados.items():
        g,r=posterior(l,b,plazo)
        resto+=v*r/3**b
        for s,m in g.items():
            primeros[b+s]+=v*m
    ajuste=cortar(estados,primeros,b,p,hasta)
    if not excluir:
        for q in range(b+p,tope+1):
            assert datos[q][1]<=ajuste[q]<=primeros[q]<=datos[q][2]
    cola=resto+sum(Fraction(n if q>hasta else ajuste[q],3**q)
                   for q,n in primeros.items() if q>tope)
    return cola


def antes(raiz,otro,r,tope,plazo):
    t=r
    for l,u in raiz-otro:
        g,_=posterior(l,0,plazo)
        t+=sum(Fraction(n,3**s) for s,n in g.items() if s<=tope)
    return t


def comparar(resumen,archivo,b,p,limite,hasta,plazo,salida,patrones):
    pesos=perfil(archivo)
    datos=defaultdict(dict)
    with resumen.open() as f:
        for fila in csv.DictReader(f):
            a,q,_,_,v,n,m=map(int,list(fila.values())[:7])
            datos[a][q]=v,n,m
    assert datos.keys()==pesos.keys()
    piloto=212383
    r0,resto=raices(piloto,limite)
    tope=max(datos[piloto])
    s=Fraction(datos[piloto][tope][0],3**tope)
    cota=mas_tarde(piloto,set(),datos[piloto],b,p,limite,hasta,plazo)
    base=s-cota
    print("Piloto",piloto,"q",tope,"s entre",decimal(base),"y",decimal(s),
          "pendiente combinada a lo sumo",decimal(s*pesos[piloto]/32768))
    with salida.open("w") as f:
        print("padre,peso,comunes,piloto,otro,fijo,cola_piloto,antes,despues,diferencia",file=f)
        for a,w in pesos.items():
            if a==piloto:
                continue
            r,_=raices(a,limite)
            compartido=r&r0
            inicial=antes(r0,r,resto,tope,plazo)
            cola=mas_tarde(a,compartido,datos[a],b,p,limite,hasta,plazo)
            otro=Fraction(datos[a][tope][0],3**tope)
            margen=((w-pesos[piloto])*base-w*(s-otro+inicial+cola))/32768
            print(a,w,len(compartido),s,otro,s-otro,cota,inicial,cola,margen,sep=",",file=f)
            print(a,"comunes",len(compartido),"hasta",decimal(inicial),
                  "tras",decimal(cola),"diferencia al menos",decimal(margen),flush=True)
            assert margen>Fraction(37,10**6)
            for q in range(tope+1):
                t=w*datos[a][q][0]-pesos[piloto]*datos[piloto][q][0]
                assert Fraction(t,32768*3**q)>Fraction(387,10**6)
    with patrones.open("w") as f:
        print("cifras,corte,desnivel,brutos,netos",file=f)
        for q in range(b+p,hasta+1):
            if umbral(q)-umbral(q-1)!=2:
                continue
            for l in range(umbral(q-p)+1,umbral(q)-p+1):
                m,n=sufijos(tuple(umbral(q-p+j)-l for j in range(p+1)))
                print(p,q,l-umbral(q-p),n,m,sep=",",file=f)


if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Activar los controles")
    ap=ArgumentParser()
    for nombre in ["b","p","limite","hasta","plazo"]:
        ap.add_argument("--"+nombre,required=True,type=int)
    for nombre in ["resumen","archivo","salida","patrones"]:
        ap.add_argument("--"+nombre,required=True,type=Path)
    comparar(**vars(ap.parse_args()))
