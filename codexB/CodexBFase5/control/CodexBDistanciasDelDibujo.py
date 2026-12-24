"""Codex B · R303–318. Distancia entre sitios con dibujos iguales.

Contraste de tres cálculos: enumerar las dos progresiones de cada
palabra, condensar por peso y tiempo, y conservar sólo el tiempo mínimo.
Los testigos grandes se recorren con T en enteros arbitrarios.
"""
from collections import Counter
from pathlib import Path
import runpy

A = runpy.run_path(str(Path(__file__).with_name("CodexBCuatroCifras.py")))
U, tipo, orden, lee, FILAS, extiende = (
    A[k] for k in ("U","tipo","orden","lee","FILAS","extiende"))
if not __debug__:
    raise RuntimeError("Ejecutar sin la opción -O")


def centrado(r,m):
    d=r%m
    return d if 2*d<=m else d-m


def tiempo(p,z,c):
    return p+2*z+2*max(0,(z-p)//2)+(c and p>0 and z==0)


def minimos(K):
    """En k guardamos (distancia, caso, r, P, L, h, diferencia con signo)."""
    # Siempre sirve el perfil de k-1 pasos impares y la salida D.
    tabla=[(3,'puro',0,0,0,0,-3)]+[
        (9<<(k-1),'AD',0,k-1,k-1,1,9<<(k-1)) for k in range(1,K+1)]
    alto=1<<(1+5*K//2)
    base=(-18*pow(29,-1,alto))%alto
    for k in range(1,K+1):
        M=1<<(5*k//2)
        d=centrado(6+9*(base%M),9*M)
        if abs(d)<tabla[k][0]:
            tabla[k]=(abs(d),'puro',k,0,0,0,d)
    v=pow(87,-1,alto)
    for p in range(K):
        # h es el cociente impar de la distancia con signo entre 9·2^(L+3c).
        for c in (0,1):
            a=(13 if c else 5)*v
            for r in range(1+3*c,K-p):
                m=1<<(1+5*r//2)
                h=a & (m-1)
                if h+h>m:
                    h-=m
                d=abs(h)
                # Una mejora exige 2^(z+3c) |h| < 2^r pues L ≥ p+2z.
                if d.bit_length()+3*c>r:
                    continue
                for z in range(min(r-3*c-d.bit_length(),K-1-p-r)+1):
                    k=p+z+1+r
                    L=tiempo(p,z,c)
                    valor=(9*d)<<(L+3*c)
                    if valor<tabla[k][0]:
                        tabla[k]=(valor,'C' if c else 'AD',r,p,L,h,(9*h)<<(L+3*c))
        # Divide por tres manteniendo un representante no negativo.
        v=(v+alto*(((-v)*(alto%3))%3))//3
    return tabla


def palabra_a_palabra(n,tabla):
    pares=[((2,1),(8,1))]
    for k in range(n+1):
        menor=None
        for (x,m),(y,l) in pares:
            M=9*min(m,l)
            d=(y-x)%M
            assert d and m&(m-1)==0 and l&(l-1)==0
            a=min(d,M-d)
            menor=min(menor or a,a)
        assert menor==tabla[k][0]
        print("Ancho",k,"palabras",len(pares),"mínimo directo",menor)
        if k<n:
            pares=[(extiende(x,m,j),extiende(y,l,j))
                   for (x,m),(y,l) in pares for j in range(4)]


def por_estados(n,tabla):
    # Cada estado conserva el tipo final y los dos relojes.
    estados={(2,0,0),(8,0,0)}
    ref=[t[0] if t[1]=="puro" else 9<<k for k,t in enumerate(tabla[:n+1])]
    total=0
    for i in range(n):
        mejores={}
        for a,l,p in estados:
            if (a,p) not in mejores or mejores[a,p]>l:
                mejores[a,p]=l
            for r in range(n-i):
                k=r+i+1
                for c in ((0,1) if a==2 else (0,)):
                    # Se usa la congruencia de R307 sin quitar factores de dos.
                    m=1<<(1+3*c+5*r//2)
                    h=centrado((312 if c else 15)*pow(261*3**p,-1,m),m)
                    ref[k]=min(ref[k],(9*abs(h))<<l)
            total+=1
        for p in range(i+1):
            assert min(mejores.get((a,p),10**9) for a in (2,8))==tiempo(p,i-p,0)
            assert mejores[2,p]==tiempo(p,i-p,1)
        estados={(b,l+s,p+w) for a,l,p in estados
                 for nombre,b,_,s,w,_ in FILAS if tipo(nombre)==a}
    assert all(m==t[0] for m,t in zip(ref,tabla))
    print("Estados de la tabla de ocho filas",total,"hasta ancho",n)


def pareja(p,r,h):
    # Los primeros p enlaces consumen un impar cada uno.
    m=1<<(2+(5*r+1)//2)
    u=(15*pow(261*3**p,-1,m))%m
    x=(9*u<<p)-1
    y=(9*(u+h)<<p)-1
    assert x>0 and y>x and (261*3**p*h-15)%(1<<(1+5*r//2))==0
    a,b=x,y
    for i in range(p+r+1):
        esperada=2 if i<=p else 3
        assert orden(lee(a))==orden(lee(b))==esperada
        a=U(a)[0]
        b=U(b)[0]
        if i==p:
            assert (a%9,b%9)==(2,8)
    print("Ancho",p+r+1,"testigos 9·2^p·(u,u+h)−1 con p,u,h",p,u,h,
          "cifras distintas tras el bloque",orden(lee(a))!=orden(lee(b)))
    return y-x


def principal():
    t=minimos(2048)
    assert all(x[0]<=y[0] for x,y in zip(t,t[1:]))
    palabra_a_palabra(8,t)
    por_estados(42,t)
    print("Clasificación de mínimos conservados 1..2048",dict(Counter(x[1] for x in t[1:])))
    print("Salidas C elegidas",*(i for i,x in enumerate(t) if x[1]=="C"))
    for w in (8,16,20,21,32,64,100,128,256):
        k0=(306*(w+3)+126)//127
        k1=next(k for k,(d,*_) in enumerate(t) if (d<<k)>=(3**k<<w))
        assert k1<=k0
        print("Bits",w,"37w",37*w,"cota R315",k0,"primer k según la distancia exacta",k1)
    for p,r,h in ((1,3,1),(449,4,1),(961,5,1),(11200,7,3)):
        d=pareja(p,r,h)
        if p<11200:
            assert d==t[p+r+1][0]
        else:
            assert 64*d<(9<<11208)
    for k in (45,46,47,48):
        d=t[k][0]
        print("Ancho",k,"distancia mínima",d,"suficiente con 21 bits",(d<<k)>=(3**k<<21))


if __name__=="__main__":
    principal()
