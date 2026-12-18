"""Una sola tabla de sufijos por D para los 6800 padres de la copa."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import csv

from inversas import cuenta, decimal


def estado(r):
    w = 0
    y = r
    for j in range(1,17):
        w += y%2
        y = (3*y+1)//2 if y%2 else y//2
        assert 3**w >= 2**j
    assert 11 <= w <= 16 and y%3
    return w,y


def contraste(archivo,piloto,h,dmax,salida):
    restos = [int(x.split()[0]) for x in archivo.read_text().splitlines()]
    assert len(restos) == 6800 and restos == sorted(set(restos)) and restos[2452] == 212383
    perfil = (piloto/"datos/perfil_30.txt").read_text().strip()
    assert 1 <= dmax <= 10
    tablas = []
    for d in range(dmax+1):
        tabla = {}
        cuenta(h,d,perfil,tabla)
        tablas.append(tabla)
    clases = defaultdict(list)
    for r in restos:
        w,y = estado(r)
        clases[w,y % 3**dmax].append(r)
    total = [0]*(dmax+1)
    orden = []
    print("H",h,"D máximo",dmax,"estados usados",len(clases))
    with salida.open("w",newline="") as f:
        escritor = csv.writer(f,lineterminator="\n")
        escritor.writerow(["peso","residuo","cantidad","primero"]+
                           ["D"+str(d) for d in range(dmax+1)])
        for (w,c),rs in sorted(clases.items()):
            v = [tablas[d][w,c % 3**d] for d in range(dmax+1)]
            assert v == sorted(v,reverse=True) and v[-1] > 0
            escritor.writerow([w,c,len(rs),rs[0]]+v)
            orden.append((Fraction(v[0]-v[-1], v[0]),w,c,len(rs),rs[0]))
            for i,n in enumerate(v):
                total[i] += n*len(rs)
            if 212383 in rs:
                print("Estado de 212383",w,c,"cantidad",len(rs),"mejora relativa",
                      decimal(orden[-1][0]))
    for i,n in enumerate(total):
        print("D",i,"fracción media",decimal(Fraction(n,6800*2**(h-16))),
              "mejora sobre la caída",decimal(Fraction(total[0]-n,total[0])))
    for nombre,fila in (("menor",min(orden)),("mayor",max(orden))):
        print("Mejora",nombre,decimal(fila[0]),"estado y cantidad e inicial",*fila[1:])
    print("Grupos con ganancia",sum(t[3] for t in orden if t[0]>0))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Se necesita assert")
    p = ArgumentParser(description=__doc__)
    for nombre in ("archivo","piloto","salida"):
        p.add_argument("--"+nombre,type=Path,required=True)
    p.add_argument("--h",type=int,required=True)
    p.add_argument("--dmax",type=int,required=True)
    contraste(**vars(p.parse_args()))
