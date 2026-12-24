"""Codex B · R329–338. Recuperar los tipos desde el reloj y probar
el coste mínimo en sitios y viajeros con dos recorridos distintos."""
from pathlib import Path
import runpy
from itertools import product

A=runpy.run_path(str(Path(__file__).with_name("CodexBCuatroCifras.py")))
T,U,W,M,lee,orden,tipo,FILAS=(A[k] for k in
    ("T","U","W","M","lee","orden","tipo","FILAS"))
if not __debug__:
    raise RuntimeError("Ejecutar sin la opción -O")
W=set(W)
V=(3,5,2,1)


def lineales():
    for m in range(2,13):
        signos=[]
        for a,b,c in product(range(m),repeat=3):
            por_d={}
            for f,t,_,l,p,_ in FILAS:
                z=(l*a+p*b+c*((t==8)-(tipo(f)==8)))%m
                if por_d.setdefault(orden(f),z)!=z:
                    break
            else:
                assert all(por_d[d]==a*V[d]%m for d in range(4))
                signos.append((a,b,c))
        assert signos==[(a,a,a) for a in range(m) if 4*a%m==0]
    print("Coeficientes en los módulos 2 a 12 verificados")


def decodifica(palabra,b):
    t=(b+sum(V[z] for z in palabra))%2
    vuelta=[t]
    for z in reversed(palabra):
        t=1-t if z==3 else int(z==2)
        vuelta.append(t)
    return [2+6*s for s in reversed(vuelta)]


def cuadro(k=42):
    indice={}
    total=0
    for r in sorted(W):
        x=T(T(r))
        assert x%9==8 and x<1<<21
        tipos=[8]
        sitios=[x]
        palabra=[]
        tiempo=peso=b=0
        for _ in range(2*k):
            f=lee(x)
            palabra.append(orden(f))
            b+=int(f=="B")
            x,l,p=U(x)
            tipos.append(x%9)
            sitios.append(x)
            tiempo+=l
            peso+=p
        assert tiempo+peso+int(tipos[-1]==8)==sum(V[z] for z in palabra)+1+4*b
        vuelta=decodifica(palabra,(tiempo+peso+1)%2)
        assert vuelta==tipos
        for i in range(k+1):
            llave=(bytes(palabra[i:i+k]),vuelta[i+k])
            assert indice.setdefault(llave,sitios[i])==sitios[i]
            total+=1
    print("Representantes",len(W),"k",k,"posiciones",total,"sitios",len(indice),
          "tipos recuperados",len(W)*(2*k+1))


def horizonte():
    for w in (8,16,21,64,128,256,1000):
        n=next(k for k in range(3*w+1) if 3**k*2**w<4**k*(12+3*(k%2)))
        print("Bits de sitio",w,"primer cuadrado por altura",n)


def directa(x,k):
    # Se rehace el reloj clásico por unidades y se cuenta cada 3z+1 aparte.
    total=0
    palabra=0
    for _ in range(k):
        palabra=4*palabra+orden(lee(x))
        while True:
            total+=1
            if x%2:
                x=3*x+1
                total+=1
            x//=2
            if x%9 in (2,8):
                break
    return palabra,total%2


def altura():
    for k in range(11):
        alto=(12+3*(k%2))<<k
        indices={}
        for y in range(2,alto):
            if y%9 not in (2,8):
                continue
            f,s=directa(y,k)
            llave=(f,s^(y%9==8))
            if llave in indices:
                x=indices[llave]
                assert y==alto-1 and y-x==9<<k
                break
            indices[llave]=y
        else:
            raise ValueError("Falta la pareja extrema")
    print("Umbrales de sitios hasta k=10 verificados")


def viajeros():
    for w in range(18,24):
        k0=w-3 if w%6 in (0,5) else w-2
        todos=[x for z in range(0,1<<w,M) for r in W if (x:=r+z)<1<<w]
        par=None
        for k in (k0-1,k0):
            indices={}
            for x in sorted(todos):
                llave=directa(T(T(x)),k)
                if llave in indices:
                    assert k<k0
                    par=indices[llave],x
                    break
                indices[llave]=x
            else:
                assert k==k0
        assert par
        print("Bits de viajero",w,"viajeros",len(todos),"mínimo",k0,
              "pareja al quitar una cifra",*par)


if __name__=="__main__":
    lineales()
    cuadro()
    horizonte()
    altura()
    viajeros()
