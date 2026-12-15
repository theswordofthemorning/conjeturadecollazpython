"""Reloj mínimo de los ocho niveles con todas las pendientes del origen sobre uno."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from control_meseta import iterar
from control_pares_separados import padres
from control_salida_ocho import escribir

M = 589824


def llegadas(k,tope):
    # Un paso inicial par común. El sitio inferior es z, el alto 3^k(z+1)-1.
    pila = [(0,1,0,(3**k-1)//2,0,k)]
    while pila:
        z,h,x,y,p,q = pila.pop()
        if p==q and x==y:
            yield h,z
            continue
        if h>=tope or abs(p-q)>tope-h:
            continue
        for t in (0,1):
            a,b = x+t*3**p,y+t*3**q
            pila.append((z+(t<<h),h+1,a//2+(a%2)*(a+1),b//2+(b%2)*(b+1),p+a%2,q+b%2))


def decidir(plazos):
    mejor = {}
    for k,tope in enumerate(plazos,1):
        for L,z in llegadas(k,tope):
            for w in range(11,17):
                if (w,k) in mejor and mejor[w,k][0]<16+k+L:
                    continue
                y = 3**k*(z+1)-1
                s = k
                for i in range(L+1):
                    u = iterar(y,i)[1]
                    while 3**(w+s+u)<1<<(16+s+i):
                        s += 1
                valor = 16+s+L,L,k,s,z
                if (w,k) not in mejor or valor<mejor[w,k]:
                    mejor[w,k] = valor
    return mejor


def obtener(r,x,w,opciones,visitas):
    H,L,k,s,z = min(opciones[w,i] for i,v in enumerate(visitas,1) if v)
    p = w+2
    q = (z+1)*pow(3,-(s-k),1<<L)%(1<<L)
    u = ((q<<s)-1-x)*pow(3,-p,1<<(s+L))%(1<<(s+L))
    assert q%2 and (x+1+3**p*u)%(1<<(s+L))==q<<s
    n = r+M*u
    b,j,B = visitas[k-1]
    menor = b+B*(u>>k)
    J = j+s-k+L
    X = iterar(n,16)[0]
    assert (iterar(menor,j)[0]+1)<<k==X+1
    y,wp = iterar(n,H)
    Y,v = iterar(menor,J)
    assert 0<menor<n and y==Y and v<=wp+2 and 2**J*3**(wp+2-v)<=9<<H
    assert all(3**iterar(n,i)[1]>2**i for i in range(1,H+1))
    return [r,w,k,s,L,z,n,menor,H,J,y]


def ejecutar(salida,plazos):
    niveles = {r:v for r,*v in map(json.loads,(salida/'vecinos_20261215.jsonl').read_text().splitlines())}
    opciones = decidir(plazos)
    cuenta = Counter()
    ultimos = []
    with (salida/'adelanto_niveles_20261215.jsonl').open('w') as f:
        for r,x,w in padres():
            dato = obtener(r,x,w,opciones,niveles[r])
            H = dato[8]
            # Todo aspirante a H o menos tuvo que aparecer en el recorrido.
            assert all(H-16-i<=plazos[i-1] for i,v in enumerate(niveles[r],1) if v)
            cuenta[H] += 1
            if H>=50:
                ultimos.append(r)
            escribir(f,dato)
    print('Plazos examinados por nivel',plazos)
    print('Reloj mínimo entre los niveles y padres',sorted(cuenta.items()))
    print('Últimos',ultimos)


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--plazos',type=int,nargs=8,required=True)
    args = parser.parse_args()
    ejecutar(args.salida,args.plazos)
