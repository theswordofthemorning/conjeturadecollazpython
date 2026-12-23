"""Red funcional de los 6800 padres. Cada origen tiene una salida exacta.

Sin argumentos recuenta los 6800 representantes en el índice cero.
Con un entero positivo muestra la entrada y las primeras salidas. La
opción --entradas lista las ramas inmediatas de cada vértice visitado.
"""
import argparse
from collections import Counter
from functools import lru_cache
from itertools import groupby
from pathlib import Path
import runpy

R = runpy.run_path(str(Path(__file__).with_name('CodexBRelevos.py')))
M, W, P, T, traza, entradas, ficha = (
    R[k] for k in ('M', 'W', 'P', 'T', 'traza', 'entradas', 'ficha'))
assert __debug__


@lru_cache(250000)
def elige(z):
    for d, grupo in groupby(entradas(z,0,44),lambda a:a[0]):
        opciones = [(-traza(a,d)[1],a) for _,a in grupo]
        p,a = min(opciones)
        return a,d,-p
    raise ValueError(z)


def proyecta(x):
    i = 0
    while x%3 == 0 and x%M not in W:
        x = T(x)
        i += 1
    return i,elige(x)


@lru_cache(75000)
def salida(w):
    assert w%M in W
    z,p = w,0
    for k in range(1,46):
        p += z%2
        z = T(z)
        a,d,q = elige(z)
        if (a,d)!=(w,k):
            assert 6<=k and d<=k and d<45 and traza(a,d)==(z,q)
            return a,k,d,p,q,z
    raise ValueError(w)


def laterales(w):
    k = salida(w)[1]
    y,z = 0,w
    for j in range(k):
        inv = [2*z]+([(2*z-1)//3] if z%3==2 else [])
        for a in inv:
            if a!=y and (a%3 or a%M in W):
                yield j,a
        y,z = z,T(z)


def grado(w):
    k = salida(w)[1]
    admitidos = [j for j,_ in laterales(w)]
    z = T(T(w))
    indices = ([0] if w%3 else []) + [1]
    for j in range(2,k):
        if z%9 in (2,8):
            indices.append(j)
        z = T(z)
    assert admitidos==indices and 4<=len(indices)<=min(35,k)
    return len(indices)


def predecesores(w):
    conocidos = set()
    for j,a in laterales(w):
        v,i,_ = elige(a)
        u,k,d,_,_,z = salida(v)
        assert (u,k,d,z)==(w,i+1,j,T(a)) and v not in conocidos
        conocidos.add(v)
        yield j,v


def ruta(x, limite, mostrar=False):
    i,(w,d,t) = proyecta(x)
    print(x,'entra después de',i,'en',ficha(w),'a fecha',d,'con peso',t)
    for _ in range(limite):
        v,k,j,p,q,z = salida(w)
        print(w,'→',v,'en',z,'fechas',k,j,'pesos',p,q,
              'vector',k-j,p-q,'grado',grado(w))
        if mostrar:
            for capa,x0 in predecesores(w):
                print('   capa',capa,'desde',ficha(x0))
        if v==w:
            assert w==159
            return
        w = v


def censo():
    for z in (1,2,27,159,35655,P(6471,0),P(327679,406667)):
        ruta(z,4)
    B = [(w,*salida(w),grado(w)) for w in sorted(W)]
    print('Representantes de índice cero',len(B))
    for i, titulo in [(2,'Primer corte'),(3,'Cita'),(7,'Grado')]:
        print(titulo,sorted(Counter(b[i] for b in B).items()))
    print('Comparación con la salida')
    for h in (-1,0,1):
        print(h,sum((v>w)-(v<w)==h for w,v,*_ in B))
    assert [w for w,v,*_ in B if w==v]==[159]
    for w,v,k,j,p,q,z,t in B:
        assert traza(w,k)==(z,p) and traza(v,j)==(z,q)
        assert elige(z)==(v,j,q)
    print('Todos los acuerdos verificados')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('x',type=int,nargs='?')
    parser.add_argument('--pasos',type=int,default=6)
    parser.add_argument('--entradas',action='store_true')
    a = parser.parse_args()
    if a.x is None:
        censo()
    elif a.x<=0 or a.pasos<0:
        parser.error('Se necesita un entero positivo y un límite no negativo')
    else:
        ruta(a.x,a.pasos,a.entradas)


if __name__=='__main__':
    main()
