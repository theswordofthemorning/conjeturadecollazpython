"""Construye una copia sincronizada de un viajero w en cada padre.

Sin opciones, prueba w=27 en los 6800 padres, verifica cada paso y deja
la huella de la tabla. --padre r muestra una sola fila y el número
completo. --tabla genera el CSV reproducible con los índices completos.
Se usa la variante con cuatro pasos impares del tramo final.
"""
import argparse
import csv
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import runpy
import sys

R = runpy.run_path(str(Path(__file__).with_name('CodexBRelevos.py')))
M,W,T,P,traza = (R[k] for k in ('M','W','T','P','traza'))
L = 1792
C = 3**21
assert __debug__


@lru_cache(None)
def semillas(plazo):
    inv = [1]
    for _ in range(1,plazo):
        x = inv[-1]
        inv.append((x+C*(x%2))//2)
    previos = {}
    for b in range(2,plazo-1):
        parte = 3*inv[b]
        for a in range(1,b):
            # Una colisión con b menor sirve para toda extensión posterior.
            previos.setdefault((inv[a]+parte)%C,b*plazo+a)
    return inv,previos


def palabra(U,plazo=L):
    inv,previos = semillas(plazo)
    for j in range((plazo-4)//2+1):
        tope = plazo-1-2*j
        for d in range(tope,2,-1):
            par = previos.get((U-9*inv[d])%C)
            if par is not None:
                b,a = divmod(par,plazo)
                if b<d:
                    return (tope-d,tope-b,tope-a,tope)
        U = (4*U+1)%C
    return None


def ajusta(a):
    for u in range(32):
        A,p = traza(P(a,u),21)
        if p==16:
            assert 0<A<3**18
            return u,A
    raise AssertionError(a)


def indice(w,A,plazo=L):
    U = (w-27*A*pow(2,1-plazo,C))%C
    assert U%9 in {0,1,3,6,7}
    f = palabra(U,plazo)
    if f is None:
        return None
    i,j,k,m = f
    B = 27*(1<<i)+9*(1<<j)+3*(1<<k)+(1<<m)
    n,res = divmod((T(w)<<plazo)-B-81*A,3*C)
    assert not res and n>=0 and 0<=i<j<k<m<plazo
    return n,f


def construye(a,w):
    u,A = ajusta(a)
    n,f = indice(w,A)
    t = u+32*n
    x = P(a,t)
    assert x%M==a and t>=0
    # Validación directa con el mapa del laboratorio, sin usar la fórmula.
    z,p = traza(x,21)
    assert (z,p)==(A+3**18*n,16)
    visitadas = []
    for j in range(L):
        if z%2:
            visitadas.append(j)
        z = T(z)
    assert tuple(visitadas)==f and z==T(w)
    return (a,u,A,*f,t,x)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('w', nargs='?', type=int, default=27)
    parser.add_argument('--padre',type=int)
    parser.add_argument('--tabla',action='store_true')
    args = parser.parse_args()
    w = args.w
    if w<=0 or w%M not in W or (args.padre is not None and args.padre not in W):
        parser.error('Se necesita un viajero positivo y un padre de la lista')
    etiquetas = sorted(W) if args.padre is None else [args.padre]
    huella = sha256()
    writer = csv.writer(sys.stdout,lineterminator='\n')
    columnas = ('padre','u','A','i','j','k','m','t','x')
    if args.tabla:
        writer.writerow(columnas)
    menor = mayor = None
    for a in etiquetas:
        fila = construye(a,w)
        x = fila[-1]
        if menor is None or x<menor[-1]:
            menor = fila
        if mayor is None or x>mayor[-1]:
            mayor = fila
        huella.update((','.join(map(str,fila))+'\n').encode('ascii'))
        if args.tabla:
            writer.writerow(fila)
    if not args.tabla:
        print('Viajero',w,'objetivo',T(w),'fecha',21+L,'peso',16+4)
        print('Padres distintos verificados',len(etiquetas))
        print('SHA-256 de las filas CSV sin cabecera',huella.hexdigest())
        print('Más pequeño, padre u A i j k m',*menor[:-2])
        print('Más grande, padre u A i j k m',*mayor[:-2])
        print('Bits de los extremos',menor[-1].bit_length(),mayor[-1].bit_length())
        if args.padre is not None:
            print('Índice',menor[-2])
            print('Valor',menor[-1])


if __name__=='__main__':
    main()
