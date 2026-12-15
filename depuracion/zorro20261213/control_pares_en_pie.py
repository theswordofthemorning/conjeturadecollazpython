"""Una fórmula según el peso, sin búsqueda de preimágenes en cada padre."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import json

from verificar_bloques import avanza


def comprobar(ruta,pendientes):
    grupos = Counter()
    for r in json.loads(pendientes.read_text()):
        x,w = avanza(r,16)
        j = (3**w).bit_length()-17
        assert j>=0 and (1<<(16+j))<3**w<1<<(17+j)
        s = next(i for i in range(1,5) if 3**(w+i)>1<<(16+j+i+2))
        residuo = (1 if s%2==0 else 3)*2**s-1
        H = 16+j+s+2
        t = ((residuo<<j)-x)*pow(3,-w-2,1<<(H-16))%(1<<(H-16))
        n = r+589824*t
        X = avanza(n,16)[0]
        z = X>>j
        m = (z-1)//2
        assert X==z<<j and z%(1<<(s+2))==residuo
        assert avanza(n,16+j)==(z,w) and 0<m<n
        assert all(3**avanza(n,i)[1]>2**i for i in range(1,H+1))
        B = (1<<(s+1))*3**(w+2)
        assert B<=9<<H
        for i in (0,1,13):
            assert avanza(n+(9<<H)*i,H)[0]==avanza(m+B*i,s+1)[0]
        grupos[w,j,s,residuo,H] += 1
    print('Peso, pares, impares, resto tras los pares, H y cantidad')
    print(sorted(grupos.items()))
    assert sum(grupos.values())==6800 and max(g[-1] for g in grupos)==30
    fisicos = list(map(json.loads,(ruta/'enlace_previo_20261215.jsonl').read_text().splitlines()))
    print('Padres que agotan este plazo con la fórmula de peso y con F',
          sum(c for (*_,h),c in grupos.items() if h==30),sum(z[1]==25 for z in fisicos))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta',type=Path,required=True)
    parser.add_argument('--pendientes',type=Path,required=True)
    args = parser.parse_args()
    comprobar(args.ruta,args.pendientes)
