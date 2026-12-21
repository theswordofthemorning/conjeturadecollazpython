"""Precios de los pasos pares de una palabra de visitante u origen."""
from argparse import ArgumentParser
from pathlib import Path


def precios():
    for j in range(16,390):
        piso = 0
        while 3**piso<=2**j:
            piso += 1
        yield j,piso,j+10
        for w in range(10 if j==16 else piso,j+11):
            a = 2**(15+j)
            b = 3**w
            abajo = a//b
            yield w,abajo,(a+b-1)//b


if __name__=='__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--salida', type=Path,required=True)
    with p.parse_args().salida.open('w',encoding='utf-8') as f:
        for fila in precios():
            print(*fila,file=f)
