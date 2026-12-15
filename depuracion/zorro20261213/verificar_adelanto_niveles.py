"""Examen de todos los sitios pares por dos tablas de T y una revisión física de cada fila."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from pathlib import Path
import json
import numpy as np

from verificar_bloques import avanza


@cache
def tabla(h):
    return np.array([avanza(i,h) for i in range(1<<h)],dtype=np.int64)


def avanzar(x,L):
    w = np.zeros_like(x)
    for h in (L//2,L-L//2):
        a,b = tabla(h)[x%(1<<h)].T
        x = a+(3**b)*(x>>h)
        w += b
    return x,w


def primeros(k,L):
    vistos = set()
    for inicio in range(0,1<<L,1<<19):
        z = np.arange(inicio,min(inicio+(1<<19),1<<L),2,dtype=np.int64)
        a,p = avanzar(z,L)
        b,q = avanzar(3**k*(z+1)-1,L)
        for Z in z[(a==b)&(p==q+k)]:
            Z = int(Z)
            y = 3**k*(Z+1)-1
            for i in range(1,L+1):
                x,v = avanza(Z,i)
                if avanza(y,i)==(x,v-k):
                    vistos.add((i,Z%(1<<i)))
                    break
    return vistos


def ejecutar(ruta,pendientes):
    datos = list(map(json.loads,(ruta/'adelanto_niveles_20261215.jsonl').read_text().splitlines()))
    assert [a[0] for a in datos]==sorted(json.loads(pendientes.read_text()))
    visitas = {r:v for r,*v in map(json.loads,(ruta/'vecinos_20261215.jsonl').read_text().splitlines())}
    topes = {i:max(H-16-i for r,_,_,_,_,_,_,_,H,_,_ in datos if visitas[r][i-1])
             for i in range(1,9)}
    tablas = {k:primeros(k,L) for k,L in topes.items()}
    print('Primeras reuniones por nivel',[(i,len(tablas[i])) for i in sorted(tablas)],flush=True)

    @cache
    def mejor(w,k):
        candidatos = []
        for l,u in tablas[k]:
            y = 3**k*(u+1)-1
            pesos = [avanza(y,i)[1] for i in range(l+1)]
            d = next(s for s in range(k,k+160)
                     if all(3**(w+s+p)>2**(16+s+i) for i,p in enumerate(pesos)))
            candidatos.append((16+d+l,l,k,d,u))
        return min(candidatos)

    conteo = Counter()
    for r,w,k,s,L,z,n,m,H,J,y in datos:
        assert (H,L,k,s,z)==min(mejor(w,i) for i,v in enumerate(visitas[r],1) if v)
        assert n%589824==r and 0<m<n and H==16+s+L
        X,p = avanza(n,16)
        assert p==w and (X+1)%(1<<(s+1))==1<<s
        assert (3**(s-k)*((X+1)>>s)-1)%(1<<L)==z
        b,j,B = visitas[r][k-1]
        assert J==j+s-k+L and m==b+B*(n//(9<<(16+k)))
        assert (avanza(m,j)[0]+1)<<k==X+1
        assert avanza(n,H)[0]==avanza(m,J)[0]==y
        assert all(3**avanza(n,i)[1]>2**i for i in range(1,H+1))
        for t in (1,3):
            assert avanza(n+(9<<H)*t,H)[0]==avanza(m+B*(t<<(s-k+L)),J)[0]
        conteo[H] += 1
    print('Verificación por los sitios pares y los 6800 orígenes',sorted(conteo.items()))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    args = parser.parse_args()
    ejecutar(args.ruta,args.pendientes)
