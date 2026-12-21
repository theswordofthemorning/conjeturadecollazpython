"""Reconstrucción independiente por numeradores. n-e9de91fdee de erichou."""
from fractions import Fraction as F
from itertools import product
from collections import Counter


def directo(y, n):
    w = 0
    for i in range(n):
        e = y % 2
        y = (y * (1+2*e)+e)//2
        w += e
    return y,w


def fin(a, q=0):
    """Sigue con denominador constante 3**q hasta uno de los dos signos o repetición."""
    Q = 3**q
    vistos = set()
    w = 0
    while abs(a) != Q and a not in vistos:
        vistos.add(a)
        e = a % 2
        a = ((1+2*e)*a+e*Q)//2
        w += e
    return (a//Q if abs(a)==Q else 0), len(vistos),w


def filas():
    pares = []
    n = 0
    for r in range(2,12):
        q = 3**r
        for m in range(1,q//3,2):
            if m%3==0: continue
            s,l,w = fin(-m,r)
            n += 1
            assert s==1
            f = l-2*w
            if not (11*m+7*pow(2,2*r-14+f,q))%q:
                pares.append((r,m,f))
    print('Cruces',n,'válidos',len(pares),pares)
    assert len(pares)==7
    return pares


def techos(datos, d):
    # Para j=0, L0/2^E ≤ (1+2^(1-E))/9. Para j=1, L0/2^E ≤ 9.
    cotas = {(0,j):6+2*(1-j)-d for j in (0,1)}
    for p,j in product(range(1,11), range(2)):
        Q=3**(11-p-2*j) if 11-p-2*j>=2 else 0
        for r,m,f in datos:
            k = 11-p-2*j-r
            if k<0:continue
            diff = p+6*j+d-f+2*k
            lam = m*F(2)**diff/Q
            if j==1:
                assert lam>9
                continue
            if 9*lam>3:continue
            if 9*lam<=1:
                assert d==-1 and k<=1 and diff>=0 and 9*lam-F(1,8)>F(3,8)
                assert F(3,8)*F(17,12)**3>1
                E = 11
            else:
                resta = 9*lam-1
                E = 0
                while (1<<E)*resta<=1: E+=1
                assert (1<<E)*resta<=2<(1<<(E+1))*resta
            cotas[p,j]=max(E,cotas.get((p,j),-1))
    return cotas


def candidatos(cotas,d):
    # Y=-n/Q. En vez de levantar X a 40 bits se recorre la progresión de n.
    ntest=naltos=exitos=0
    for (p,j),cap in cotas.items():
        i=1-j
        q=11-p
        Q=3**q
        for E in range(cap+1):
            g=E-6-p-2*i+d
            n0=(-7*pow(11,-1,Q)*pow(2,16+g,Q))%Q
            assert n0%3
            for n in range(n0, ((2**E+2*i)*Q)//9**i+1,Q):
                H=9**i*n-2*i*Q
                if H<Q:continue
                a=(-n*pow(Q,-1,64))%64
                phi=int(a%4!=0 or a==40)
                if p<phi or (p==phi and (phi or g>0 or (g==0 and n*3**11<=473632*Q))):continue
                ntest+=1
                sign,t,w=fin(-H,q)
                if sign!=-1 or t-w!=E:continue
                naltos+=1
                s,t,w=fin(-9**j*n+2*j*Q,q)
                if s==1 and t-2*w==8+g+2*p+4*j:exitos+=1
    print('d',d,'cotas',cotas,'precio',ntest,'altos',naltos,'dos',exitos)
    assert not exitos


def salidas():
    for k,p,u,c in [(4,2,7,160),(5,0,5,32)]:
        r=11-p
        n=(473632+c*3**r)//2**u
        assert n*2**u==473632+c*3**r
        assert fin(-n,r)==(1,30-u,r)
        e,h,w=fin(-9*n+2*3**r,r)
        assert e==-1 and (h,w)==({4:(14,7),5:(18,10)}[k])
        assert (-n*pow(3**r,-1,64))%64 in set(range(0,64,4))-{40}
        # Todo z de la clase que reúna las dos etiquetas con diferencia k
        # produce el mismo empalme para z + múltiplos de 2^14.
        cuenta=Counter()
        for z in range(1,1<<14,2):
            a,b=3**k*z-1,z-1
            l=v=0
            for j in range(1,15):
                a,e=directo(a,1);l+=e
                b,e=directo(b,1);v+=e
                if a==b and v==l+k:
                    cuenta[j]+=1
                    break
        print('k',k,'en los 8192 restos impares de z',sum(cuenta.values()),dict(sorted(cuenta.items())))
        z=2431
        assert directo(3**k*z-1,14)==(974,8-k) and directo(z-1,14)==(974,8)
        U=3**k*z
        llegadas=[]
        for e in range(1,k+1):
            z1=U//3**e
            for j in range(1,15):
                a,w=directo(U-1,j)
                b,h=directo(z1-1,j)
                if a==b and w+e==h:
                    llegadas.append((e,j));break
        print('U mod 16384',U%16384,'primeras fechas del laboratorio',llegadas)
        for M in (32,33,34,47,72,121,216):
            # Rehacer la elección por CRT con un s válido amplio, seguir ambas órbitas.
            D=2**14
            residuo=z*pow(3,17+k-M,D)%D
            s=residuo+D*((473632*pow(2,-M,3**11)-residuo)*pow(D,-1,3**11)%(3**11))
            s+=3**(M+18)*D
            x,t=divmod(2**M*s-473632,3**11)
            y,b=divmod(3**p*x-c,2**u)
            assert t==b==0 and 0<y<x and x%2048==928
            assert F(s,3**11)>3*(3**(M+3)+2)
            for i,j in ((0,30),(1,M+14)):
                A,l=directo(9**i*x+2*i,j)
                B,h=directo(9**i*y+2*i,j-u)
                assert A==B and l-h==p and A>2
        print('7 pares levantados, 14 contactos verificados')


def principal():
    assert __debug__
    assert fin(-473632,11)==(1,30,11)
    assert fin(-9*473632+2*3**11,11)==(-1,17,9)
    assert -473632*pow(3**11,-1,2048)%2048==928
    assert not any(directo(x,8)[1]<=1 and directo(9*x+2,8)[1]<=2 for x in range(256))
    a=filas()
    for d in (-1,0,1):candidatos(techos(a,d),d)
    salidas()


if __name__=='__main__':
    principal()
