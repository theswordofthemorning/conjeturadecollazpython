"""Segunda vía. Para cada lectura binaria usar un representante concreto
y recorrer las preimágenes del vecino con todas las paridades admisibles.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import product
import json
from pathlib import Path

from verificar_bloques import avanza, clasificar


def clases(largo):
    for h in range(1,largo+1):
        for w in product((1,0),repeat=h):
            if w[0] == 0 or w[-1] == 0:
                continue
            pares = [i for i,p in enumerate(w) if p == 0]
            if any(j-i < 3 for i,j in zip(pares,pares[1:])):
                continue
            x = 1 << h
            for t,p in enumerate(w):
                if avanza(x,t)[0]%2 != p:
                    x += 1 << t
            z,u = avanza(x,h)
            assert u == sum(w)
            palabra = ''.join('PI'[p] for p in w)
            # En cada impar retirado queda fijado cuántos pares del centro
            # se han retirado. El sitio de muestra comparte todas las cifras
            # ternarias necesarias con cualquier otra realización de la lectura.
            indices = [i for i,p in enumerate(w) if p][::-1]
            pila = [(z-1,0,0)]
            while pila:
                y,i,e = pila.pop()
                if i == u:
                    k = e-len(pares)
                    assert 1 <= k <= 6
                    yield palabra,k,y-(x << k)
                    continue
                if e < len(pares)+6:
                    pila.append((2*y,i,e+1))
                if y%3 == 2:
                    assert e > sum(a > indices[i] for a in pares)
                    pila.append(((2*y-1)//3,i+1,e))


def verificar(largo,pendientes,salida):
    datos = [(r,*avanza(r,16)) for r in sorted(json.loads(pendientes.read_text()))]
    assert len(datos) == 6800
    posiciones = {}
    for w,k,c in clases(largo):
        posiciones.setdefault((k,c),set()).add(w)
    print('Pares hallados por trayectorias',len(posiciones))
    posibles = set()
    for (k,c),palabras in posiciones.items():
        for r,x,p in datos:
            a = clasificar(r,16-k,(x << k)+c,p+2)
            assert a != 1
            if a == 2:
                posibles.update((w,k,c,r) for w in palabras)
    filas = (salida/'visitas_menos_uno_20261215.jsonl').read_text().splitlines()
    print('Cruces, padres con visita, mínima longitud',len(datos)*len(posiciones),
          len(posibles),min(len(w) for w,_,_,_ in posibles))
    assert len(filas) == len(posibles)
    for fila in map(json.loads,filas):
        w,k,d,r,x,m,j,B,n,z,u,b,i,D = fila
        posibles.remove((w,k,2**k-d-1,r))
        assert n%589824 == r and n < 9 << (16+len(w))
        assert avanza(r,16)[0] == x and avanza(n,16+len(w)) == (z,u)
        for l,p in enumerate(w):
            assert avanza(n,16+l)[0]%2 == int(p == 'I')
        assert avanza(m,j)[0] == ((x+1)<<k)-d-1
        assert D == B << (k+len(w))
        y,v = avanza(b,i)
        assert y+1 == z and v <= u+2 and 0 < b < n
        assert D == 2**i*3**(u+2-v) <= 9 << (16+len(w))
        assert avanza(b+D,i)[0]+1 == avanza(n+(9 << (16+len(w))),16+len(w))[0]
    assert not posibles
    print('Longitudes de los seis testigos',dict(Counter(len(json.loads(f)[0]) for f in filas)))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    parser.add_argument('--largo',type=int,required=True)
    args = parser.parse_args()
    verificar(args.largo,args.pendientes,args.salida)
