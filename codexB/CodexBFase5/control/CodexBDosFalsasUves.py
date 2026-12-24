"""Codex B · R319–328. Contrastes exactos de los dibujos engañosos.

Para las dos ramas largas se salta el primer tramo de impares.
El resto se lee con T. Las comparaciones con los puntos que se
saltaron se hacen por la valuación binaria del punto más uno.
"""
from pathlib import Path
import runpy

A=runpy.run_path(str(Path(__file__).with_name("CodexBCuatroCifras.py")))
U,orden,lee=(A[k] for k in ("U","orden","lee"))
if not __debug__:
    raise RuntimeError("Ejecutar sin la opción -O")


def eleva(objetivo,n):
    p=1
    for j in range(4,n+1):
        m=1<<j
        if (261*pow(3,p,m)-objetivo)%m:
            p+=m>>3
        assert (261*pow(3,p,m)-objetivo)%m==0
    return p


def recorrido(x,n):
    posiciones=[x]
    for _ in range(n):
        posiciones.append(U(posiciones[-1])[0])
    return posiciones


def letras(ruta):
    return "".join(lee(x) for x in ruta)


def dibujo(ruta):
    return "".join(str(orden(lee(x))) for x in ruta)


def en_subida(x,p,a):
    # U^i(9·a·2^p−1)+1 = 9·a·3^i·2^(p−i), 0 ≤ i ≤ p.
    assert a%2
    z=x+1
    b=(z & -z).bit_length()-1
    return b<=p and (z>>b)==9*a*3**(p-b)


def retraso(p,r):
    x,y=(9<<p)-1,(9<<(p+1))-1
    a,b=recorrido(x,p+r+1),recorrido(y,p+r+1)
    assert set(a[:p+2]).isdisjoint(b[:p+2])
    assert a[p+1]==b[p+2]
    assert dibujo(a[:-1])==dibujo(b[:-1])=="2"*(p+1)+"3"*r
    print("Encuentro diferido p",p,"bits",p+5,"lectura",p+1+r,"índices",p+1,p+2)
    if p==1:
        print("Primeras dos ramas",a,b)


def ejemplo(p):
    # Los prefijos son disjuntos. La valuación en 2 obliga a i=j
    # y entonces quedarían dos coeficientes distintos, 47 y 7.
    q=9*3**p
    assert (29*q+1)%32==0
    a,b=(recorrido(c*q-1,13) for c in (47,7))
    d,e=dibujo(a),dibujo(b)
    l=next(i for i,v in enumerate(zip(d,e)) if v[0]!=v[1])
    assert d[:l]=="302"+"3"*(l-3)
    assert (a[3]%9,b[3]%9)==(2,8)
    t=(29*q+1)//32
    assert 29*a[3]-4==9*47*t and 29*b[3]-16==9*14*t
    assert set(a[:l+1]).isdisjoint(b[:l+1])
    assert all(not en_subida(z,p,7) for z in a[:l+1])
    assert all(not en_subida(z,p,47) for z in b[:l+1])
    print("Ramas 47 y 7, p",p,"bits",p+9,"lectura",p+l,"margen",l-9,
          "tramos finales",letras(a[:l]),letras(b[:l]),"contactos 0")
    return l-9


def principal():
    retraso(1,2)
    for r in range(3,6):
        retraso(eleva(15,2+(5*r+1)//2),r)
    for r in range(1,8):
        p=eleva(-1,5+(5*r+1)//2)
        assert ejemplo(p)==r-6
    for c in (0,1,2,4,8,16,32,64):
        r=9+c
        n=5+(5*r+1)//2
        p=eleva(-1,n)
        assert p+9+c==p+r and p<1<<(n-2)
        print("Garantía algebraica para margen",c,"módulo 2^"+str(n),"p",p)


if __name__=="__main__":
    principal()
