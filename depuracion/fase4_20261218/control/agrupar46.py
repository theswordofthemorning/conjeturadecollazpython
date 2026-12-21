"""Reunir las llegadas al corte por peso, resto ternario menos uno y signo."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
from fractions import Fraction
import csv
import hashlib
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from separar import leer, escala
from cruceCitas import queda
from ganancia import camino
from creciente import hijos
from resumen import presentar


def seguir(j,w,c,s,d,masa,total):
    if not queda(j,w,c,s,d):
        return
    if j==46:
        total[w,c%3-1,s] += masa
        return
    for sucesor in hijos(w,c,s,d,22):
        seguir(j+1,*sucesor,masa,total)


def cinco(tabla):
    total = Counter()
    for r,k,_,_,_,m0,m1,_,_ in leer(tabla):
        if k<3:
            continue
        sitios = camino(r,k)
        w30 = sitios[30][0]
        s = 1
        for j in reversed(range(30,len(sitios))):
            w,x = sitios[j]
            if j+1<len(sitios) and x%3==1:
                s = x%2
            d = 6+w-w30
            if not queda(j,w,x%3**d,s,d):
                break
        else:
            w,x = sitios[-1]
            d = 6+w-w30
            seguir(len(sitios)-1,w,x%3**d,1,d,(m0,m1)[s],total)
    return total


def calcular(per30, tabla, codigos, fisicos, cinco46, detalle):
    assert codigos.read_bytes()==fisicos.read_bytes()
    print("Desglose por llegada", hashlib.sha256(codigos.read_bytes()).hexdigest())
    masas = {(c,s,w):n for w,c,s,n in leer(per30)}
    hist = Counter()
    for c,s,w,delta,z,u,k in leer(codigos):
        hist[w+delta,z,u] += masas[c,s,w]*k
    print("Unidades pendientes a D=22",sum(hist.values()))
    assert sum(hist.values())==5536717434495277599
    descuento = cinco(tabla)
    assert descuento==Counter({(w,z,u):c for w,z,u,c in leer(cinco46)})
    assert sum(descuento.values())==58847847009
    aporte = Fraction(0)
    cuantos = 0
    with detalle.open("w") as f:
        print("w,z,s,resto,cinco,d,e",file=f)
        for (w,z,s),n in sorted(hist.items()):
            if n==0:
                continue
            k = descuento[w,z,s]
            d = escala(w,z,s)
            e = d+1+3*z
            assert n>=k
            assert 3**w > 2**46 and 3**(w+s) >= 3*2**46
            print(w,z,s,n,k,d,e,sep=",",file=f)
            cuantos += 1
            aporte += Fraction(n-k,2**(e+4))
    N = 589824*2**31*3**14
    anterior = Fraction(4707694971855129852455,4712001307589763661824)
    print("Grupos con masa",cuantos,"ganancia global",aporte/N)
    print("Piso tras las citas",anterior+aporte/N)
    print("Porcentaje global",presentar(100*(anterior+aporte/N)))
    print("Fracción del resto anterior",presentar(aporte/N/(1-anterior)))


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("per30","tabla","codigos","fisicos","cinco46","detalle"):
        p.add_argument("--"+nombre,type=Path,required=True)
    calcular(**vars(p.parse_args()))
