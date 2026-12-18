"""Intervalos de la densidad en 16, con descarte simultáneo en el dígito B."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
import csv
from fractions import Fraction
from functools import lru_cache
from pathlib import Path

from inversas import decimal


def centros(a):
    x=a
    for _ in range(16):
        x=(3*x+1)//2 if x%2 else x//2
    assert x%3==2 and 0<x//3<a
    return (x,13),(3*x+2,14)


def inicios(a,limite):
    # Agrupar por (d-16,c) las funciones 2^d(t-c) después del último
    # factor de 3 común. Se agrupan los restos sólo en la etapa siguiente.
    frontera=Counter()
    nucleos=[]
    for y,e in centros(a):
        pila=[(y,e,0)]
        while pila:
            x,f,d=pila.pop()
            p=(1<<d)*3**f
            assert p>589824 or (p==589824 and x>=a)
            if f==0:
                assert d>=20
                nucleos.append((d-16,x))
            elif x%3:
                if d+f==16+limite:
                    frontera[f]+=1
                else:
                    if x%3==2:
                        pila.append(((2*x-1)//3,f-1,d+1))
                    pila.append((2*x,f,d+1))
    resto=sum(n*Fraction(16,15)**f for f,n in frontera.items())*Fraction(81,4**limite)
    return nucleos,resto


def preparacion(a,b,limite,omitir=frozenset()):
    nucleos,resto=inicios(a,limite)
    modulo=3**b
    ceros=set()
    activos=defaultdict(Counter)
    restoj=Counter()
    for l,x in nucleos:
        comun=(l,9*x-(a<<l)) in omitir
        # Al consumir q cifras, x es el candidato para el representante t.
        pila=[(l,0,0,x)]
        while pila:
            l,q,t,x=pila.pop()
            if 2**l<3**(q+2):
                assert x<a+589824*t
                ceros.update(range(t,modulo,3**q))
            elif q==b:
                if not comun:
                    activos[t][l]+=1
            elif l==limite+q:
                if not comun:
                    restoj[q]+=1
            else:
                pila.append((l+1,q,t,2*x))
                u=0
                while (x+(u<<(16+l)))%3!=2:
                    u+=1
                assert u<3
                z=x+(u<<(16+l))
                pila.append((l+1,q+1,t+3**q*u,(2*z-1)//3))
    resto+=sum(n*Fraction(81*3**q,4**(limite+q)) for q,n in restoj.items())
    pendientes=Counter()
    for t,v in activos.items():
        if t not in ceros:
            pendientes.update(v)
    return len(ceros),pendientes,resto


@lru_cache(None)
def posterior(l,b,plazo):
    # Cada hijo par tiene el peso de su padre. Cada hijo impar recibe un tercio.
    niveles={0:1}
    gastos=Counter()
    for d in range(1,plazo+1):
        a=Counter()
        piso=(1<<(l+d))
        for s,n in niveles.items():
            a[s]+=n
            if piso<3**(s+b+3):
                gastos[s+1]+=n
            else:
                a[s+1]+=n
        niveles=a
    resto=Fraction(sum(3**s*n for s,n in niveles.items())*3**(2*b+4),4**(l+plazo))
    assert resto+sum(Fraction(n,3**s) for s,n in gastos.items())<=Fraction(3**(2*b+4),4**l)
    return gastos,resto


def calcular(resumen,b,limite,plazo,salida):
    datos=defaultdict(dict)
    with resumen.open() as f:
        for fila in csv.DictReader(f):
            a,q,centro,doble,vivos,neto,bruto=(int(x) for x in list(fila.values())[:7])
            assert centro+doble+vivos==3**q
            datos[a][q]=vivos,neto,bruto
    with salida.open("w") as f:
        print("padre,q,vivos,primeros_no_filtrados,tras_filtro,nuevos,cola_num,cola_den",file=f)
        for a,c in datos.items():
            tope=max(c)
            assert 0<=b<tope<=plazo and limite>=(3**(tope+2)).bit_length()-1-tope
            n,estados,resto=preparacion(a,b,limite)
            assert n+c[b][0]==3**b
            pagos=Counter()
            for l,v in estados.items():
                g,r=posterior(l,b,plazo)
                resto+=v*r/3**b
                for s,m in g.items():
                    pagos[b+s]+=v*m
            futuro=resto+sum(Fraction(v,3**i) for i,v in pagos.items() if i>tope)
            print("Padre",a,"activos",sum(estados.values()),"resto sin desplegar",decimal(resto),
                  "vivo en 16 entre",decimal(Fraction(c[tope][0],3**tope)-futuro),
                  "y",decimal(Fraction(c[tope][0],3**tope)),"margen",decimal(futuro),flush=True)
            for q in range(tope,b,-1):
                vivos,neto,bruto=c[q]
                assert neto<=pagos[q]<=bruto
                assert 3*c[q-1][0]==vivos+neto
                assert Fraction(vivos,3**q)>futuro
                print(a,q,vivos,bruto,pagos[q],neto,futuro.numerator,futuro.denominator,sep=",",file=f)
                futuro+=Fraction(pagos[q],3**q)


if __name__=="__main__":
    p=ArgumentParser()
    p.add_argument("--resumen",required=True,type=Path)
    p.add_argument("--salida",required=True,type=Path)
    p.add_argument("--b",required=True,type=int)
    p.add_argument("--limite",required=True,type=int)
    p.add_argument("--plazo",required=True,type=int)
    calcular(**vars(p.parse_args()))
