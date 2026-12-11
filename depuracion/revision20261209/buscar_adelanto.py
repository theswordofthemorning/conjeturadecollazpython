"""Busca el menor plazo dentro de una caja finita mediante presupuestos racionales exactos."""

import argparse
from fractions import Fraction

import numpy as np


def rangos(plazo):
    # La reserva mínima es uno o 2^k/3^s para algún prefijo de longitud k.
    valores = sorted((Fraction(2**k,3**s),k,s) for k in range(plazo+1)
                     for s in range(k+1) if 2**k >= 3**s)
    indices = {(k,s):i for i,(_,k,s) in enumerate(valores)}
    infinito = len(valores)
    par = np.full(infinito+1,infinito,dtype=np.int32)
    impar = par.copy()
    for i,(_,k,s) in enumerate(valores):
        if k < plazo:
            par[i] = indices[k+1,s]
            impar[i] = indices.get((k+1,s+1),0)
    return par, impar, infinito


def grafo(nivel_max, radio):
    # g es el contador de m menos el contador de X, con la ventaja inicial.
    ancho = 2*radio+1
    total = (2*nivel_max+1)*ancho
    hijos = [np.full(total+1,total,dtype=np.int32) for _ in range(2)]
    ds = np.arange(-radio,radio+1,dtype=np.int64)
    for g in range(-nivel_max,nivel_max+1):
        ids = (g+nivel_max)*ancho+ds+radio
        for e in (0,1):
            if g>=0:
                x = (e-ds)%2
                m = 3**g*x+ds
            else:
                m = np.full_like(ds,e)
                x = 3**(-g)*m+ds
            h = g+e-x%2
            u = np.where(x%2,(3*x+1)//2,x//2)
            v = np.where(m%2,(3*m+1)//2,m//2)
            pot = np.array([3**abs(g+e-p) for p in (0,1)],dtype=np.int64)[x%2]
            d = np.where(h>=0,v-pot*u,u-pot*v)
            dentro = (np.abs(h)<=nivel_max) & (np.abs(d)<=radio)
            hijos[e][ids[dentro]] = (h[dentro]+nivel_max)*ancho+d[dentro]+radio
    return hijos, nivel_max*ancho+radio, (nivel_max+2)*ancho+radio


def buscar(plazo, nivel, radio):
    par, impar, infinito = rangos(plazo)
    hijos, muerto, inicio = grafo(nivel,radio)
    valores = np.full(len(hijos[0]),infinito,dtype=np.int32)
    valores[muerto] = 0
    elecciones = []
    pendientes = {-1,1}
    for t in range(1,plazo+1):
        a = par[valores[hijos[0]]]
        b = impar[valores[hijos[1]]]
        elecciones.append(np.packbits(b<a,bitorder="little"))
        valores = np.minimum(a,b)
        valores[muerto] = 0
        for signo in sorted(pendientes):
            i = inicio+signo
            if valores[i]!=0:
                continue
            palabra = []
            for decisiones in reversed(elecciones):
                if i==muerto:
                    break
                e = (int(decisiones[i//8])>>(i%8)) & 1
                palabra.append(str(e))
                i = hijos[e][i]
            assert i==muerto and len(palabra)==t
            print("signo",signo,"primer plazo en caja",t,"".join(palabra),flush=True)
            pendientes.remove(signo)
        if not pendientes:
            break
    for signo in sorted(pendientes):
        print("sin testigo en la caja y plazo indicados para",signo)


if __name__ == "__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--plazo",type=int,required=True)
    p.add_argument("--nivel",type=int,required=True)
    p.add_argument("--radio",type=int,required=True)
    args=p.parse_args()
    if not (0<=args.plazo<=1000 and 2<=args.nivel<=12 and 1<=args.radio<=1000000):
        p.error("Rango implementado: plazo 0..1000, nivel 2..12, radio 1..1000000.")
    buscar(args.plazo,args.nivel,args.radio)
