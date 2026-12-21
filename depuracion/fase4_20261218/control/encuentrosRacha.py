"""Centros positivos y su realización. T y F continúan tras la llegada a 1."""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
import csv
import sys


@dataclass(frozen=True,order=True)
class Centro:
    longitud: int
    fecha: int
    r: int
    s: int
    u: int
    reflejo: int


def uno(m,s):
    pares = 0
    for j in range(4*s+1):
        if m==1:
            return j if pares==s else None
        if m%2:
            m=(3*m-1)//2
        else:
            pares+=1
            m//=2
    return None


def candidatos(tope,radio):
    mejores = defaultdict(list)
    pot = [3**k for k in range(2*tope+4)]
    # Los centros pares mejoran si quitamos el primer paso. Para
    # s>=2 el valor final determina s, pues M<=2^s<2*3^(s-1).
    for r in range(1,radio+1,2):
        u,w = r,0
        for L in range(1,2*(tope+1)+1):
            if u%2:
                w+=1
                u=3*u+1
            u//=2
            if u>=pot[-1]:
                continue
            s = bisect_right(pot,u)
            B = w-s
            if not 1<=B<=tope:
                continue
            if mejores[B] and mejores[B][0].longitud<L:
                continue
            m = pot[s]-u
            if m>1<<s:
                continue
            j = uno(m,s)
            if j is not None:
                if mejores[B] and L<mejores[B][0].longitud:
                    mejores[B].clear()
                mejores[B].append(Centro(L,j,r,s,u,m))
    return mejores


def fisico(n,plazo):
    impares = 0
    for _ in range(plazo):
        if n%2:
            impares+=1
            n=3*n+1
        assert n%2==0
        n//=2
    return n,impares


def realiza(B,H,c):
    L=c.longitud
    M=3**B
    t=0
    while 3**(B+t)<=2**(L+t):
        t+=1
    assert t>=1 and 3**(B+t-1)<=2**(L+t-1)
    div=3**t
    a=(-(c.r+1)*pow(2**L,-1,div))%div
    X=a+div*(((-pow(M,-1,2**H)-a)*pow(div,-1,2**H))%2**H)
    periodo=div*(1<<H)
    while X<=(2**t)*(c.r+1):
        X+=periodo
    for i in (0,1):
        Y=X+i*periodo
        x=M*Y
        m=(1<<t)*((2**L*Y+c.r+1)//div)-1
        assert 0<m<x and (x+1)%2**H==0 and x%3**B==0
        assert fisico(m,t)==(2**L*Y+c.r,t)
        assert fisico(c.r,L)==(c.u,B+c.s)
        z,w=fisico(m,L+t+H)
        assert fisico(x,H)==(z,H)
        assert w==B+t+H and z+1==3**H*((x+1)>>H)
        if H>=16 and B>=2:
            assert x%589824==262143
        if i==0:
            testigo=x,m
    return (t,a,*testigo)


def ejecutar(op):
    datos=candidatos(op.hasta,op.radio)
    requerido=max(2**datos[B][0].longitud//3**B for B in range(1,op.hasta+1))
    print("radio mínimo que controla también empates",requerido,file=sys.stderr)
    assert requerido<=op.radio
    mejor=csv.writer(sys.stdout,lineterminator="\n")
    mejor.writerow(["B","L","t","desfase","H_minimo","r","s","u","M","empates","residuo_X"])
    with op.ejemplos.open("w",encoding="utf-8") as archivo:
        tabla=csv.writer(archivo,lineterminator="\n")
        tabla.writerow(["B","H","x","m","pasos_x","pasos_m"])
        for B in range(1,op.hasta+1):
            c=min(datos[B])
            assert c.fecha<=op.fecha
            t,a,x,m=realiza(B,op.fecha,c)
            mejor.writerow([B,c.longitud,t,c.longitud+t,c.fecha,c.r,c.s,c.u,c.reflejo,len(datos[B]),a])
            tabla.writerow([B,op.fecha,x,m,op.fecha,op.fecha+c.longitud+t])


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--hasta",type=int,required=True)
    p.add_argument("--radio",type=int,required=True)
    p.add_argument("--fecha",type=int,required=True)
    p.add_argument("--ejemplos",type=Path,required=True)
    op=p.parse_args()
    assert 1<=op.hasta<=1000 and op.radio>0 and 1<=op.fecha<=8192
    ejecutar(op)
