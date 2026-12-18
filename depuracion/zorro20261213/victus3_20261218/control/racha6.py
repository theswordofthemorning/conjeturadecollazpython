"""Control independiente por bloques del encuentro con seis impares de más."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache


T0, PASO = 1825774398, 81*2**26
N, A = 212383+589824*T0, 589824*PASO
M = (512*N-1241)//729
X, Z = 5601506796893237, 1867168932297745


def avanzar(x, j):
    w = 0
    for _ in range(j):
        w += x % 2
        x = (3*x+1 if x%2 else x)//2
    return x,w


def clase(l):
    """Elige la salida con dos pares para n y par-impar para el socio."""
    assert l>=1
    c = 1 if l%2 else 3
    return ((c<<l)-Z-1)*pow(3,-33,2**(l+2))%2**(l+2)


def ejemplo(l, v):
    k = clase(l)+(v<<(l+2))
    t = T0+PASO*k
    n, m = N+A*k, M+(k<<51)
    h = l+44
    assert t<81*2**(h-16)*(v+1) and n==212383+589824*t
    assert 0<m<n and 729*m+1241==512*n
    x,u = avanzar(n,h-2)
    z,r = avanzar(m,h+7)
    assert (u,r)==(28+l,33+l) and x==3*z+2 and z%12==2
    y = x//4
    assert avanzar(n,h)==(y,h-16) and avanzar(m,h+9)==(y,h-10)
    assert y%729==((X+1)*pow(3*365,l,729)-1)*pow(4,-1,729)%729
    return t,n,m,y


@lru_cache(None)
def negativas(corte):
    """Primera llegada por F hacia delante. Independiente del árbol de Lean."""
    salida = [(0,1)]
    assert 2**(corte-1)*3**(3*corte)<4**(3*corte)
    for z in range(3,2**(corte-1),2):
        y = z
        r = i = 0
        while y>1 and r<corte and i<3*corte:
            if y%2:
                y = (3*y-1)//2
                i += 1
            else:
                y //= 2
                r += 1
        if y==1 and r<corte:
            assert i>0 and z<=2**r
            salida.append((r,z))
    return salida


def invertir(y, b, e, j, cuenta):
    """Objetivo y+b*k. Cada arista quita un impar y todos sus pares posteriores."""
    cuenta["visitados"] += 1
    # Si y+b*k es menor, verificar el candidato completo y todo el abanico par.
    if y<N or b<A:
        assert (y,b,j,e)==(M,2**51,51,0)
        assert 2*y>=N and 2*b>=A
        cuenta["soluciones"] += 1
        return
    if e==0 or y%3==0:
        return
    assert b%3==0
    d = 1 if y%3==2 else 2
    while ((y<<(d-1))+1)<<e <= 3**e*N or (b<<(d+e-1))<3**e*A:
        invertir(((y<<d)-1)//3,(b<<d)//3,e-1,j+d,cuenta)
        d += 2


def revisar(y, a, e, corte):
    b = 3**a
    assert y>=N and b>=A
    assert y<<(e+corte)>=3**e*N and b<<(e+corte)>=3**e*A
    cuenta = Counter()
    for r,z in negativas(corte):
        invertir(((y+1)<<r)-z,b<<r,e,0,cuenta)
    assert cuenta["soluciones"]==int((y,e)==(Z,33))
    print("Destino",y,"cupo",e,"raíces",len(negativas(corte)),
          "nodos",cuenta["visitados"],"soluciones",cuenta["soluciones"])


def comprobar(hasta, extras):
    assert avanzar(N,42)==(X,28) and avanzar(M,51)==(Z,33) and X==3*Z+2
    assert 3**28*A==3**34*2**42 and 729*2**51==512*A and A%2**42==0
    revisar(X,34,34,18)
    revisar(Z,33,32,18)
    revisar(Z,33,33,19)
    print("h,t,n,m,y")
    for h in range(45,hasta+1):
        e = ejemplo(h-44,0)
        if h<=50 or h in (64,96,128):
            print(h,*e,sep=",")
        ejemplo(h-44,1)
        ejemplo(h-44,97)
    for h in extras:
        e = ejemplo(h-44,0)
        print(h,"longitudes en bits",*(x.bit_length() for x in e))
    print("Trayectorias hasta",hasta,"y",len(extras),"fechas adicionales cotejadas")


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--hasta",type=int,required=True)
    p.add_argument("--extras",type=int,nargs="+",required=True)
    comprobar(**vars(p.parse_args()))
