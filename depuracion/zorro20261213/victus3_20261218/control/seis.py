"""Dos intervalos exactos para el primer aporte de seis impares en 212383."""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache

from contraste30 import sitio


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def punto(x, h):
    w = 0
    for _ in range(h):
        w += x%2
        x = paso(x)
    return w, x


def inversa(y, k, n):
    # Primero quitar en bloque las mitades que siguen a un mismo impar.
    if y<n:
        return y, 0, 0
    if k and y%3:
        d = 1 if y%3==2 else 2
        while (y<<d) <= n*3**k//2**(k-1):
            visita = inversa(((y<<d)-1)//3, k-1, n)
            if visita:
                m, j, w = visita
                return m, j+d, w+1
            d += 2


def filtrar():
    total = 0
    quedan = []
    for t in range(81):
        n = 212383+589824*t
        assert bool(inversa(n, 6, n)) == (t%9==4 or t in (3, 52))
        if t%9==4 or t in (3, 52):
            continue
        for m in range((512*n-5200+728)//729, (512*n+4000)//729+1):
            if m%2==0:
                continue
            total += 1
            c = paso(m)
            if all(101*256*3**punto(c,i)[0] >= 100*243*2**i for i in range(25)):
                quedan.append((t,m,729*m-512*n))
    assert quedan==[(54,22518783,-1241), (80,33289343,-89)]
    assert punto(39992319,11)==(10,1153079347) and punto(33289343,25)==(19,1153079347)
    assert 2**11*3**9 < 589824*81 and 39992319<212383+80*589824
    print("Control previo de impares", total, quedan)


def contar(H):
    @lru_cache(None)
    def margen(i, v):
        # Cotas por peso final sobre el precio normalizado de x+1.
        # Extender una llegada temprana con unos en las dos palabras.
        if 100*2**i>101*3**v:
            return {}
        if i==H:
            return {v:(0,0)}
        m = {}
        for b in (0,1):
            d = Fraction((1-b)*2**i,3**v)
            for w,(a,z) in margen(i+1,v+b).items():
                l,r = m.get(w,(a+d,z+d))
                m[w] = min(l,a+d), max(r,z+d)
        return m

    def admisible(i, x, v, y, u):
        delta = 2**i*(Fraction(y+1,3**u)-Fraction(x+1,3**v))
        a = margen(i,v)
        b = margen(i,u)
        return any(a[w][0]-b[w][1]<=delta<=a[w][1]-b[w][0] for w in a.keys()&b.keys())

    def cuota(v):
        return sum(Fraction(2**min(H-1,(101*3**u//100).bit_length()-1),3**(u+1))
                   for u in range(v,H))

    credito = [cuota(v) for v in range(H+1)]

    def general(i, x, v, y, u):
        if 100*2**i>101*3**min(v,u) or abs(u-v)>H-i:
            return False
        delta = 2**i*(Fraction(y,3**u)-Fraction(x,3**v))
        return -credito[u]<=delta<=credito[v]

    def abrir(prueba):
        pila = [(16,54)]
        hojas = []
        vistos = Counter()
        while pila:
            i,t = pila.pop()
            vistos[i] += 1
            n = 212383+589824*t
            m, r = divmod(512*n-1241,729)
            assert not r and 0<m<n
            v,x = sitio(t,i)
            w,y = punto(m,i+9)
            if v==w-6 and x==y:
                hojas.append((i,t,n,m,v,x))
            elif i<H and prueba(i,x,v,y,w-6):
                pila.extend([(i+1,t),(i+1,t+81*2**(i-16))])
        print(prueba.__name__, "prefijos", sum(vistos.values()), "hojas", len(hojas))
        return sorted(hojas)

    a = abrir(admisible)
    assert a==abrir(general)
    return a


def verificar(h):
    assert 16<=h<=54
    filtrar()
    hojas = contar(h)
    if h==45:
        assert [v[1] for v in hojas]==[1825774398,23506265502]
    netos = Counter()
    for i,t,n,m,w,y in hojas:
        x = inversa(y,w+2,n)
        if not x:
            netos[i] += 1
        if i==45:
            print("Encuentro", i,t,n,m,w,y, "descuento", x)
            if t==1825774398:
                assert not x and punto(m,54)==(35,2100565048834964)
                assert not inversa(y, w+5, n)
                c,b = punto(n,44)
                assert not inversa(b,c+6,n)
            else:
                assert x and punto(11857824056625223,21)==(14,y)
                assert 11857824056625223<n and 2**21*3**21<2**45*729
    print("Sin visita de hasta dos impares adicionales",sorted(netos.items()))


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--h",required=True,type=int)
    verificar(p.parse_args().h)
