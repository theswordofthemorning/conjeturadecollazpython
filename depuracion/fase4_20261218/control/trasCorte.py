"""Probar una reunión por la mitad del sitio normalizado tras un corte con signo."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import csv


def pasos(x, h):
    yield x
    for _ in range(h):
        x = (3*x+1)//2 if x%2 else x//2
        yield x


def construir(a, y, b, n, s, p, indice=0):
    # Inicio n+b*i y sitio y+a*i. El resto ternario se conserva.
    assert n>0 and b>0 and y%3 and a%6==3 and 3**s*a>=3*b
    z = int(y%3==2)
    h = 1+3*z
    A = 3**s*9**z
    C = 5*z*3**s+s*8**z
    d = (a*A//(2**h*b)).bit_length()-1
    e = h+d
    assert d>=0 and 2**e*b <= a*A < 2**(e+1)*b
    L = e+p+2
    m = 2**L
    i = (pow(A*a,-1,m)*(2**(e+p)*3**p-(A*y+C+2**e)))%m
    i += indice*m
    i += max(0,1+max(n-y,2**e*n-A*y-C,A*y+C-2**(e+1)*n)//m)*m
    N = n+b*i
    Y = y+a*i
    ruta = list(pasos(Y, L))
    clave = [1,1,0]*z+[s]+[0]*d+[1]*p+[0,0]
    assert [x%2 for x in ruta[:-1]] == clave
    assert all(x%3==2 for x in ruta[:3*z]) and ruta[3*z]%3==1
    x = ruta[e]
    assert 2**e*x == A*Y+C and N<=x<2*N
    assert (x+1) % 2**(p+2) == 2**p*(3**p%4)
    v = x//2
    socio = list(pasos(v,p+1))
    assert 0 < v < N and ruta[-1]==socio[-1] and ruta[-2]!=socio[-2]
    alta = min(ruta)>=N
    assert alta or p<4
    return i,L,d,N,v,alta


def casos(tabla, h, p):
    cuenta = Counter()
    bajos = 0
    for r,w,t14,k,c,_,m1 in tabla:
        X = list(pasos(r,16))[-1]
        t = (-(X+1)*pow(3**(w+2),-1,2**(h-16))) % 2**(h-16)
        assert t%2**14 == t14 and c==728 and m1>0
        n = r+589824*t
        y = list(pasos(n,h))[-1]
        assert y+1 == 3**(h-16)*((X+3**(w+2)*t+1)//2**(h-16))
        a = 3**(k+h-28)
        b = 9*2**h
        i,L,d,N,v,alta = construir(a,y,b,n,1,p)
        ruta = list(pasos(N,h+L))
        assert ruta[h]==y+a*i and ruta[-1]==list(pasos(v,p+1))[-1]
        assert min(ruta)>=N or p<4
        assert N%589824==r and all(x%2 for x in ruta[16:h])
        cuenta[d] += 1
        bajos += not alta
    print("H",h,"p",p,"casas por d",sorted(cuenta.items()),"con descenso",bajos)


def bordes(p):
    casos = Counter()
    for s in (0,1):
        for resto in (1,2):
            for b in [2,8,16,32,256,65536,2**46]:
                for d in [0,1,2,7,15,47]:
                    for lado in (-1,1):
                        z = int(resto==2)
                        # Sitios junto a cada lado del umbral de escala.
                        a = b*2**(1+3*z+d)//(3**s*9**z)
                        a = a-a%6+3+lado*6
                        if 3**s*a<3*b:
                            continue
                        for i in [0,3,100]:
                            *_,alta = construir(a,resto,b,100,s,p,i)
                            casos[resto,s,alta] += 1
    print("Bordes",p,"resto, signo, sin descenso",sorted(casos.items()))


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tabla",type=Path,required=True)
    p.add_argument("--casos",nargs="+",required=True)
    o = p.parse_args()
    with o.tabla.open() as f:
        datos = list(csv.reader(f))
    tabla = [list(map(int,a)) for a in datos[1:]]
    assert len(tabla)==6800
    for caso in o.casos:
        h,p = map(int,caso.split(","))
        assert h>=30 and p>=1
        casos(tabla,h,p)
        bordes(p)
