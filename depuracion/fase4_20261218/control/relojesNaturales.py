"""Cruce a tamaño real de la condición periódica con la espera sin cota."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import escribir
from precioNatural import pase, t

CAMPOS = ('L n u k periodo abiertas sin_cita solo_libre solo_corta '
          'intermedia larga_final larga_sigue')


def calcular(tope):
    anteriores = {}
    for l in range(tope+1):
        x0 = 1<<l
        tramos = []
        for n in range(l+1):
            m = 1<<n
            u = 0
            while 3*m<=x0:
                m *= 3
                u += 1
            k = m.bit_length()-1
            tramos.append((n,u,k,m,[0]*7,set()))
        for x in range(x0,2*x0):
            v,w,alta = x,0,True
            for n,u,k,m,r,imagen in tramos:
                d = anteriores.get(v)
                libre = d is None
                if libre:
                    r[1] += 1
                alta = alta and 1<<n<=3**w
                abierta = alta and not pase(x,v,w,n,u)
                if abierta:
                    assert v not in imagen
                    imagen.add(v)
                    r[0] += 1
                    assert libre or d>n
                    if not libre:
                        if d<=k:
                            r[3] += 1
                        elif d<=l:
                            r[4] += 1
                        else:
                            z = v
                            for _ in range(l-n):
                                z = t(z)
                                if z<x0:
                                    r[5] += 1
                                    break
                            else:
                                r[6] += 1
                elif libre:
                    assert v*(1<<n) >= 3**w*(x+(1<<(l-n)))
                    r[2] += 1
                w += v%2
                v = t(v)
            z = x
            for d in range(8192):
                if anteriores.get(z,8192)<=d:
                    break
                anteriores[z] = d
                z = t(z)
            else:
                raise ValueError(('No terminó la ruta',x))
        for n,u,k,m,r,imagen in tramos:
            assert r[0]==r[1]-r[2]+sum(r[3:])
            yield l,n,u,k,m,*r


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('--tope',type=int,required=True)
    p.add_argument('--salida',type=Path,required=True)
    op=p.parse_args()
    assert 0<=op.tope<=18
    datos=list(calcular(op.tope))
    escribir(op.salida,CAMPOS,datos)
    print('Fechas',len(datos),'totales desde abiertas',*[sum(f[i] for f in datos) for i in range(5,12)])
