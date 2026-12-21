"""Control de un período completo en el umbral de paso del precio al orden."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import escribir

CAMPOS='n k u periodo desde altos abiertos hueco frontera despues sin_cita'


def filas(maximo):
    for n in range(maximo+1):
        u = 0
        while (3**u<<n)<(2<<maximo):
            periodo = 3**u << n
            k = (2*periodo-1).bit_length()-1
            assert 1<<k < 2*periodo and periodo < 2<<k
            yield n,k,u,periodo,(k+1)*periodo
            u += 1


def pase(x,z,w,n,u):
    paso = 3**u << n

    # En la entrada de la recursión a=2^d, b=3^(w+u-p).
    # El precio compara a*b con el paso y no permite p>w+u.
    def recorrer(y,a,b):
        s=a*b
        if s<paso or s==paso and y<x:
            return True
        if a>=paso:
            return False
        if b>1 and y%3==2 and recorrer((2*y-1)//3,a*2,b//3):
            return True
        return recorrer(2*y,a*2,b)

    return recorrer(z,1,3**(w+u))


def t(x):
    return (3*x+1)//2 if x%2 else x//2


def calcular(tope):
    # El diccionario almacena el menor reloj con que un positivo
    # anterior alcanzó cada valor. Se corta al llegar a un sitio que ya
    # se alcanzaba antes, o en el mismo reloj.
    if not 0<=tope<=16:
        raise ValueError('tope entre 0 y 16')
    lotes = list(filas(tope))
    resultados = {}
    anteriores = {}
    vivos = set()
    inicios = {}
    for n,k,u,m,x in lotes:
        inicios.setdefault(x,[]).append((n,k,u,m,x))
    for x in range(1,max(i+m for n,k,u,m,i in lotes)):
        for z in inicios.get(x,()):
            vivos.add(z)
            resultados[z]=[0]*6
        if vivos:
            ruta=[(x,0,True)]
            for h in range(1,tope+1):
                z,w,b=ruta[-1]
                w+=z%2
                ruta.append((t(z),w,b and 3**w>=1<<h))
            for a in tuple(vivos):
                n,k,u,m,i=a
                z,w,alto=ruta[n]
                d=anteriores.get(z)
                if not alto:
                    assert d is not None
                else:
                    r=resultados[a]
                    r[0]+=1
                    # El precio se evalúa en el representante bajo y el alto.
                    y=x%m
                    z0=z-(x//m)*3**(w+u)
                    habil=pase(x,z,w,n,u)
                    assert habil==pase(y,z0,w,n,u)
                    if habil:
                        assert d is not None and d<=m.bit_length()-1
                    else:
                        assert d is None or d>k
                        r[1]+=1
                        r[2 if d is not None and d<=k else 3 if d==k+1 else
                          4 if d is not None else 5]+=1
                if x+1==i+m:
                    vivos.remove(a)
        v=x
        for d in range(8192):
            if v in anteriores and anteriores[v]<=d:
                break
            anteriores[v]=d
            v=t(v)
        else:
            raise ValueError(('Falta concluir trayectoria',x))
    assert not vivos
    return [(*a,*resultados[a]) for a in lotes]


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--tope',type=int,required=True)
    p.add_argument('--salida',type=Path,required=True)
    op=p.parse_args()
    filas0=calcular(op.tope)
    escribir(op.salida,CAMPOS,filas0)
    print('Períodos',len(filas0),'totales',*[sum(a[i] for a in filas0) for i in (3,5,6,7,8,9,10)])
