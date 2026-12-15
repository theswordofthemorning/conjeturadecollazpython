"""Control por el origen, dos pasos físicos a la vez y normalización de pendientes."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import json

from verificar_bloques import avanza

M = 9*65536


def reunir(a,b,c,e,h):
    # a+c*t y b+e*t. Las dos pendientes son potencias de tres.
    # Después de quitar el factor común, todo resto tiene la misma masa.
    if c>e:
        return reunir(b,a,e,c,h)
    q = e//c
    D = b-q*a
    if q==1 and D==0:
        return 1<<h
    if h==0 or q>3**h or not -(1<<h)<=6*D<=q<<h:
        return 0
    return avanzar(q,D,h)


@cache
def avanzar(q,D,h):
    # La pareja representativa queda parametrizada por z, q*z+D.
    # Hacer ambas positivas y agotar físicamente las dos cifras bajas.
    k = 1 if h%2 else 2
    base = max(1,1-D)
    cuenta = 0
    for z in range(base,base+(1<<k)):
        a,s = avanza(z,k)
        b,t = avanza(q*z+D,k)
        cuenta += reunir(a,b,3**s,q*3**t,h-k)
    return cuenta


def libre(x,binario,niveles):
    if binario & (1<<(x%8)):
        return False
    for i in range(8):
        if (x+1)%(2<<i):
            return True
        if niveles & (1<<i):
            return False
    return False


def verificar(salida):
    cruces = list(map(json.loads,(salida/'cruce_radios_20261215.jsonl').read_text().splitlines()))
    plazos = [u['indice'] for u in cruces]
    assert plazos==[16,21,30,35,36]
    L = plazos[-1]
    filas = list(map(json.loads,(salida/'radios_minimos_20261215.jsonl').read_text().splitlines()))
    leidas = list(map(json.loads,(salida/'copa_radios_20261215.jsonl').read_text().splitlines()))
    assert len(filas)==len(leidas)==1918
    sumas = Counter()
    ultimos = []
    for fila,(origen,cuentas,testigo) in zip(filas,leidas,strict=True):
        r,x,w,a,b,_,(_,d,j,m,B),t = fila
        assert r==origen and len(cuentas)==len(plazos)
        R = Counter()
        for i in range(t,t+256):
            y,v = avanza(r+M*i,16)
            if libre(y,a,b):
                z,u = avanza(m+B*i,j)
                assert y+d==z and v==w and B*3**u==2**j*3**(w+2)
                A,p = avanza(y,8)
                C,q = avanza(z,8)
                R[A,C,p,q] += 1
        for l,leido in zip(plazos,cuentas,strict=True):
            cantidad = sum(f*reunir(A,C,3**p,3**q,l-8) for (A,C,p,q),f in R.items())
            assert cantidad==leido, (r,l,leido,cantidad)
            sumas[l] += cantidad
            if l==35 and not cantidad:
                ultimos.append(r)
        i,n,menor,sitio = testigo
        assert r+M*i==n and m+B*i==menor and 0<menor<n
        assert libre(avanza(n,16)[0],a,b)
        for u in (0,1,11):
            paso = u<<L
            y = avanza(n+M*paso,16)[0]
            z = avanza(menor+B*paso,j)[0]
            assert y+d==z and avanza(y,L)==avanza(z,L)
            assert u or avanza(y,L)[0]==sitio
    anterior = json.loads((salida/'cruce_desplazados_20261215.jsonl').read_text().splitlines()[-1])
    base = Fraction(anterior['formula']+anterior['copa']-anterior['ambas'],anterior['total'])
    for l,f in zip(plazos,cruces,strict=True):
        assert Fraction(f['formula'],f['total'])==base and f['ambas']==0
        assert Fraction(f['copa'],f['total'])==Fraction(sumas[l],6800<<l)
    print('Control por el origen y pares de cifras',len(filas),'testigos y',len(filas)*len(cruces),'conteos')
    print('Pendientes en 35',ultimos,'Pendientes en 36',sum(not v[1][-1] for v in leidas))
    print('Unión',base+Fraction(sumas[L],6800<<L))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    verificar(parser.parse_args().salida)
