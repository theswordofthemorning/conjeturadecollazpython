"""Comparar la salida de la franja con las dos familias en cada peso a 46."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys
import csv

sys.path.insert(0,str(Path(__file__).resolve().parent))
from persisten import fisico
from cruceCitas import queda
from trasCorte import construir, pasos


def leer(ruta):
    with ruta.open() as f:
        for fila in csv.DictReader(f):
            yield tuple(map(int,fila.values()))


def escala(w, z, s):
    a = 3**(w+s)*9**z
    b = 1 << (46+1+3*z)
    assert 3*2**46 <= 3**(w+s)
    d = 0
    while 2*b <= a:
        d += 1
        b *= 2
    assert b<a<2*b
    return d


def derecha(tabla):
    total = 0
    fisica = 0
    casos = Counter()
    for r,w,t14,k,c,m0,m1 in leer(tabla):
        # Por la lectura directa de todos los impares.
        d = escala(w+30,1,1)
        e = d+4
        assert (2**16 < 3**w and c==728 and k==w+14)
        assert all(2**(j+8) < (3**(w+8))*(1 << (j-16)) for j in range(30,47))
        total += Fraction(m1, 2**(e+4))
        # Por la construcción de índices y la trayectoria real.
        y = list(pasos(r,16))[-1]
        t = (-(y+1)*pow(3**(w+2),-1,2**30))%2**30
        assert t%2**14 == t14
        n = r+589824*t
        y = list(pasos(n,46))[-1]
        assert y%3==2
        a, b = 3**(w+32),9*2**46
        i,L,h,N,v,alta = construir(a,y,b,n,1,4)
        assert alta and h==d
        assert all(x%2 for x in list(pasos(N,46))[16:46])
        # El primer p aporta 2/2^L y las demás longitudes otro tanto.
        fisica += Fraction(4*m1,1<<L)
        casos[w,d]+=1
    assert fisica==total and sum(casos.values())==6800
    print("Prefijo de unos, peso 16 y d",sorted(casos.items()))
    print("Ganancia en unidades, p≥4",total,"en densidad global",total/(589824*2**31*3**14))


def separacion(tabla):
    tipos = Counter()
    suma = Fraction(0)
    for r,w16,d,t14,w30,c30,m0,m1 in leer(tabla):
        if m1==0:
            continue
        k0 = (25-d)//3+1
        ki = (32-d)//3
        for k in range(k0,ki+2):
            j0 = 16+d+3*k
            ruta = list(fisico(r,d,w16,k,50))
            if not all(queda(j,w,x%3**(6+w-w30),int(j<=j0),6+w-w30)
                       for j,t,x,w in ruta[:17]):
                continue
            if k<=ki:
                parte = Fraction(m1, 589824*3**14*2**(d+3*k+5))
                suma += parte if k<ki else parte*Fraction(8,7)
            _,t,y,w = ruta[16]
            s = int(46<=j0)
            z = y%3-1
            ajuste = escala(w,z,s)
            palabra = [1,1,0]*z+[s]+[0]*ajuste+[1]*4
            exigidas = min(5, j0+5-46)
            local = [x%2 for _,_,x,_ in ruta[16:16+exigidas]]
            # Desacuerdo antes del primer bit sin fijar.
            pos = next(i for i,bit in enumerate(local) if palabra[i]!=bit)
            tipos[w,z,s,pos]+=1
            # Contraste por congruencias en el sitio de fecha 46.
            # x+1=2^p q, p≥4, fija en particular x=-1 mod 16.
            fijo = 1+3*z+ajuste+4
            m = 1<<min(fijo,exigidas)
            x0 = ((-(1 << (1+3*z+ajuste))-s*8**z-5*z*3**s)
                  *pow(3**s*9**z,-1,m))%m
            assert y%m != x0
            if k==ki+1:
                # El mismo desacuerdo sirve en toda la cola.
                assert 46+pos < j0
    assert suma == Fraction(5942576603,14136003922769290985472)
    print("Entradas por −5, peso 46, resto menos uno, signo y primera discrepancia",sorted(tipos.items()))


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--unos",type=Path,required=True)
    p.add_argument("--ciudad",type=Path,required=True)
    o = p.parse_args()
    derecha(o.unos)
    separacion(o.ciudad)
