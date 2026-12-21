"""Codex B. Medida condicional, primeras llegadas y ventana con reloj libre."""
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path
from csv import writer
import numpy as np

T, K, FIN = 290, 16, 62
PREC = 10**12
casos = [(524287,32521,4,20),(458751,1671467,4,20),
         (327679,149333,0,14),(327679,160268,0,14)]

def arriba(c):
    return -int((-c*PREC)//1)

def abajo(c):
    return int(c*PREC//1)

def ultimo(A, B, l):
    # Combinatoria por último paso. Se descuenta la masa de cada primer cruce.
    prev = []
    a = F(3**(2*(B-A)),4**(l-A))
    cola = a
    explicita = F()
    for d in range(1, T+1):
        h = (3**(B-A+d)).bit_length()-1-l+A
        if h>T:
            break
        if h<d:
            continue
        n = comb(h-1,d-1)-sum(v*comb(h-f-1,d-k-1) for k,f,v in prev)
        assert n>=0
        if n==0:
            continue
        prev.append((d,h,n))
        cola -= a*F(n*3**d,4**h)
        if d>K:
            explicita += F(n,3**d)
    assert 0 <= cola <= a and explicita <= a-cola
    return prev, explicita, cola

def barrido(A, B, l):
    v = [1]
    cruces = []
    t = [3**i for i in range(T+B+1)]
    for h in range(1,T+1):
        w = [1]+[v[i-1]+v[i] for i in range(1,len(v))]+[v[-1]]
        while t[B-A+len(w)-1] > 1 << (l-A+h):
            d = len(w)-1
            n = w.pop()
            if n:
                cruces.append((d,h,n))
        v = w
    # Los pasos pares pueden situar el grado admisible por encima de len(v)-1.
    ex = sum((F(n,t[d]) for d,h,n in cruces if d>K), F())
    cola = F(sum(n*t[d] for d,n in enumerate(v))*t[B-A]**2,4**(l-A+T))
    return cruces, ex, cola

def largas(A, B):
    # longitudes de las inversiones impares, cada una de paridad determinada.
    m = FIN+1
    total = F()
    for l in (m,m+1):
        n = (l-B)//2 + B-1
        v = comb(n,B-1)
        razon = F(n+1,16*(n+2-B))
        assert 0<razon<1
        total += F(v*3**(2*(B-A)),4**(l-A))/(1-razon)
    return total

def hist(b,t):
    v = [tuple(map(int,u.split())) for u in (b/f'cuenta_{t}').read_text().splitlines()]
    assert all(1<=l<=FIN and n>0 for l,n in v) and len(dict(v))==len(v)
    return dict(v)

def tabla(q):
    c = Path(f'p{q}')/'control'
    d = [tuple(map(int, u.split(','))) for u in c.read_text().splitlines()]
    assert [j[:4] for j in d]==casos
    return {u[:4]:u[4:] for u in d}

def ventana(A,B):
    # u >= B-A+K, periodos enteros en la subfamilia.
    k,u = 2400,1600
    X = 2**16*3**u
    M,m = 2**A*3**u, 2**16*3**(B-A)
    assert k>=A and 2**k<2*M and (k+1)*M<=X and 2**k*k<X
    assert X%m==0 and X%M==0 and M%(3**(B-A+K))==0
    # Conteo exacto de palabras con peso final suficiente.
    limite = next(i for i in range(k+1) if 2*3**i>=2**k)
    cantidad = sum(comb(k,i) for i in range(limite,k+1))
    perdidas = (k-A+1)*(-(-2*X//2**k))*cantidad
    return F(perdidas,X//m)

def calcular(dir_base):
    controles = {q:tabla(q) for q in (14,K)}
    c = Path(dir_base)
    with (c/'CodexBMedidas5.csv').open('w') as a1,(c/'CodexBPorPaso5.csv').open('w') as a2, \
         (c/'CodexBPorPeso5.csv').open('w') as a3:
        res, pasos, pesos = map(writer,(a1,a2,a3))
        res.writerow(['padre','t0','J','b','tritos_libres','sin_cruce','total','posterior12',
                      'resto290_12','resto62_12','error_ventana24','inferior12','superior12'])
        pasos.writerow(['padre','t0','l','prefijos','cruces_hasta16','posterior18','resto290_18'])
        pesos.writerow(['padre','t0','tritos','primer_peso_extra','cantidad'])
        for item in casos:
            r,t,A,B = item
            for q in (14,K):
                b = Path(f'p{q}')
                h = hist(b,t)
                H, anclas, num, den = controles[q][item]
                assert H==(3**(B-A+q)).bit_length()-1+A-q
                assert sum(n for l,n in h.items() if l<=H)==anclas
                w = np.fromfile(b/f'tritos_{r}_{t}',dtype='uint8')
                assert len(w)==den==3**q and w.max()<=q and int(np.count_nonzero(w))==den-num
                for i,n in enumerate(np.bincount(w,minlength=q+1)):
                    assert i==0 or int(n)%3**(q-i)==0
                    pesos.writerow([r,t,q,i,int(n)])
                if q==14:
                    s = w
                    inicial = h
                else:
                    assert inicial==h
                    for f in w.reshape((-1,len(s))):
                        assert np.array_equal(s,np.where(f>14,0,f))
            sup = F(num,den)
            post = resto = F()
            for l,n in h.items():
                assert 3**(B-A)<2**(l-A)
                d = ultimo(A,B,l)
                assert d==barrido(A,B,l)
                arr,ex,col = d
                hasta = sum(n for k,tau,n in arr if k<=K)
                assert (hasta>0)==(l<=H)
                pasos.writerow([r,t,l,n,hasta,arriba(ex*10**6),arriba(col*10**6)])
                post += n*ex
                resto += n*col
            larg = largas(A,B)
            e = ventana(A,B)
            assert e<F(1,10**16)
            inf = sup-post-resto-larg-e
            assert 0<inf<sup<1
            fila = [r,t,A+1,B-A-2,K,num,den,arriba(post),arriba(resto),arriba(larg),
                    arriba(e*PREC),abajo(inf),arriba(sup)]
            print(*fila)
            res.writerow(fila)

if __name__=='__main__':
    if not __debug__:
        raise ValueError('se requieren comprobaciones')
    calcular('.')
