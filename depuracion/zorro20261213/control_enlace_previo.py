"""Primer F que evita el descenso ordinario en la clase, antes de prolongar la espera."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from control_pares_separados import padres
from control_rama_impar import inversas
from control_salida_ocho import escribir


def primero(r,x,w,tope):
    capa = [(r,x,w)]
    for h in range(16,tope+1):
        nuevas = []
        con_espera = None
        for n,X,p in capa:
            if 3**p<1<<h:
                continue
            for m,j,B in inversas(X,p+2,h):
                if m<n:
                    return [r,h,n,m,j,X,B,0]
                if B<9<<h and con_espera is None:
                    t = (m-n)//((9<<h)-B)+1
                    con_espera = [r,h,n+(9<<h)*t,m+B*t,j,X+3**(p+2)*t,B,t]
            for i in (0,1):
                y = X+i*3**(p+2)
                nuevas.append((n+i*(9<<h),y//2+(y%2)*(y+1),p+y%2))
        if con_espera:
            return con_espera
        capa = nuevas
    raise ValueError(r)


def ejecutar(salida,tope):
    relojes = Counter()
    esperas = Counter()
    with (salida/'enlace_previo_20261215.jsonl').open('w') as f:
        for r,x,w in padres():
            fila = primero(r,x,w,tope)
            relojes[fila[1]] += 1
            esperas[fila[-1]] += 1
            escribir(f,fila)
    print('Primera reducción directa en la clase, permitiendo espera',sorted(relojes.items()))
    print('Índices adicionales para el menor',sorted(esperas.items()))


if __name__=='__main__':
    parser = ArgumentParser()
    parser.add_argument('--salida',type=Path,required=True)
    parser.add_argument('--tope',type=int,required=True)
    args = parser.parse_args()
    ejecutar(args.salida,args.tope)
