"""Codex B. Depuración por el resto inicial y la unión de los últimos tritos."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
from csv import writer, reader
from functools import lru_cache
from math import comb
from sys import path
path.insert(0,str(Path(__file__).resolve().parent))
from CodexBCota5 import casos, hist, ultimo, largas, ventana, arriba, abajo, tabla, T, K

D,J = 22,14

@lru_cache(None)
def final(perfil):
    """Unión según el primer cruce en los últimos J impares."""
    assert len(perfil)==J
    clases = [set() for i in range(J+1)]
    total = 0
    def proc(k,l,c):
        nonlocal total
        if k and l<=perfil[k-1]:
            assert l==perfil[k-1]
            u=c*pow(2,-l,3**k)%3**k
            clases[k].add(u)
            if k==J:
                total += 1
            return
        if k<J and l+J-k<=perfil[-1]:
            proc(k,l+1,2*c)
            proc(k+1,l+1,2*c+3**k)
    proc(0,0,0)
    # Segundo cálculo. Sumar longitudes entre impares y levantar un trito.
    control = [set() for i in range(J+1)]
    def salto(k,l,z,u):
        if k and l<=perfil[k-1]:
            control[k].add(u)
            return
        if k>=J:
            return
        for h in range(l,perfil[-1]-(J-k)+1):
            j=((2-z)*(2 if h%2 else 1))%3
            a=z+j*2**h
            assert a%3==2
            salto(k+1,h+1,(2*a-1)//3,u+j*3**k)
            z*=2
    salto(0,0,3**J,0)
    assert clases==control
    # Las clases de un cruce anterior sólo tienen que aparecer cuando
    # pueden ser prefijo de una palabra sintáctica hasta la fecha final.
    # Para un cruce de longitud h_i, h_J-h_i es como mínimo J-i.
    assert all(perfil[i]-perfil[i-1] in (1,2) for i in range(1,J))
    v = sum(not any(u%3**i in clases[i] for i in range(1,J)) for u in clases[J])
    w = set(clases[J])
    for i in range(1,J):
        for u in clases[i]:
            for q in range(u,3**J,3**i):
                w.discard(q)
    assert v==len(w)
    return total,v

def filas(nombre,r,t):
    with open(nombre) as f:
        a=reader(f)
        next(a)
        return [tuple(map(int,w[2:])) for w in a if int(w[0])==r and int(w[1])==t]

def cuenta(r,t,A,B,prueba):
    c=hist(Path('p16'),t)
    n0,d0=tabla(K)[r,t,A,B][-2:]
    top=[(3**(B-A+k)).bit_length()-1+A for k in range(T+1)]
    fin=max(i for i,v in enumerate(top) if v<=T)
    assert fin>D
    # Recepción de las cuentas a 14 y 22. La misma condición de primer cruce.
    inicios={(k,l):(m,b,h) for k,l,m,b,h in filas('CodexBInicios5.csv',r,t)}
    assert len(inicios)==14*6
    gr={k:(l,a,b,h) for k,l,a,b,h in filas('CodexBNuevos5.csv',r,t)}
    assert set(gr)=={k for k in range(K+1,D+1) if top[k]-top[k-1]==2}
    # Control independiente de todos los números de palabras.
    porpeso=Counter()
    cola=F()
    for l,n in c.items():
        v,ex,z=ultimo(A,B,l)
        cola+=n*z
        for k,h,m in v:
            assert h+l==top[k]
            porpeso[k]+=m*n
            if h+l>T:
                cola+=F(m*n,3**k)
    # Un corte común en la longitud total. La suma anterior deja por pagar
    # lo que cae después de T, hasta T+l o más allá de la longitud T+l.
    simple,ajustado=Counter(c),Counter(c)
    nueva=posterior=F()
    for n in range(fin-J+1):
        d=n+J
        if d>K:
            bruta=reducida=0
            for l in range(top[n]+1,top[d]-J+1):
                if not simple[l]:
                    continue
                a,b=final(tuple(u-l for u in top[n+1:d+1]))
                bruta+=a*simple[l]
                reducida+=b*ajustado[l]
            assert bruta==porpeso[d] and reducida<=bruta
            if d<=D:
                l,a,b,h=gr.get(d,(top[d],0,0,0))
                assert l==top[d] and a==bruta and h<=b<=a and h<=reducida
                nueva+=F(h,3**d)
                usada=h
            else:
                posterior+=F(reducida,3**d)
                usada=reducida
            prueba.writerow([r,t,d,top[d],bruta,reducida,usada])
        s,a=Counter(),Counter()
        x=y=0
        for l in range(1,T+1):
            if l>top[n+1]:
                s[l]=x
                a[l]=y
                if (n+1,l) in inicios:
                    m,b,h=inicios.pop((n+1,l))
                    assert m==x and b+h<=y<=x
                    if l<top[n+1]+6 or top[n+1]-top[n]==1:
                        assert b+h==y
                    a[l]=b
            x+=simple[l]
            y+=ajustado[l]
        simple,ajustado=s,a
    assert not inicios
    sup=F(n0,d0)-nueva
    assert (sup*3**D).denominator==1
    e=ventana(A,B)
    inf=sup-posterior-cola-largas(A,B)-e
    assert 0<inf<sup<1
    if A==4:
        assert inf>F(9,10)
    else:
        assert inf>F(99,100)
    return [r,t,A+1,B-A-2,D,int(sup*3**D),3**D,arriba(posterior),arriba(cola),
            arriba(largas(A,B)),arriba(e*10**12),abajo(inf),arriba(sup)]

if __name__=='__main__':
    if not __debug__:
        raise ValueError('se requieren comprobaciones')
    with open('CodexBSaldo5.csv','w') as a, open('CodexBPorSalida5.csv','w') as b:
        p,q=writer(a),writer(b)
        p.writerow(['padre','t0','fecha','b','D','vivas','total','posterior12','cola12',
                    'largas12','ventana24','inferior12','superior12'])
        q.writerow(['padre','t0','d','l','palabras','dos_extremos','usada'])
        for item in casos:
            v=cuenta(*item,q)
            p.writerow(v)
            print(*v)
