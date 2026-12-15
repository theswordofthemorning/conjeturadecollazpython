"""Ratón y Leonas. Cierres por inversas y extensión única que toma el paso impar."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from control_cortes import abiertas, corte

AQUI = Path(__file__).resolve().parent
EXCLUIDAS = {39423, 52223, 59135}


def inversas(u, p, h):
    # Cada nodo tiene valor u + (2^j 3^e)t en toda la clase.
    pila = [(u, p, 0)]
    while pila:
        x, e, j = pila.pop()
        if e+j > h+3:
            continue
        if 3**e << j <= 9 << h:
            yield x, j, 3**e << j
        if e and x % 3 == 2:
            pila.append(((2*x-1)//3, e-1, j+1))
        # Aun sin impares posibles se prueban todas las duplicaciones.
        pila.append((2*x, e, j+1))


def medir(salida):
    originales, _ = abiertas()
    filas = [(r, y, peso+2) for r in originales if r%65536 not in EXCLUIDAS
             for y, peso in [corte(r,16)]]
    assert len(filas) == 6800
    print('Peso físico a 16', sorted(Counter(p-2 for _, _, p in filas).items()))
    print('h, filas, centro, derecho, izquierdo menor, mayor y-3^p')
    with (salida/'ramas_impares_20261215.jsonl').open('w',encoding='utf-8') as archivo:
        for h in (16,17,18):
            modulo = 9 << h
            siguientes = []
            cuenta = 0
            for r, y, p in filas:
                assert 0 < r < modulo and h-3 <= p <= h+2 and 0 < y < 3**p
                c = y%3
                assert c and (h<17 or c==2) and (h<18 or y%9==8)
                centros = list(inversas(y,p,h))
                derecha = list(inversas(3*y+c,p+1,h))
                assert centros == [(r,h,modulo)] and not derecha
                izq = sorted((x,j,b) for x,j,b in inversas((y-c)//3,p-1,h) if x<r)
                cuenta += bool(izq)
                print(json.dumps([h,r,y,p,izq[:1]], separators=(',',':')), file=archivo)
                bit = 1-y%2
                siguientes.append((r+bit*modulo, (3*(y+bit*3**p)+1)//2, p+1))
            print(h,len(filas),len(filas),0,cuenta,max(y-3**p for _,y,p in filas))
            filas = siguientes
    # Deshacer tres impares y hasta seis pares desde el objetivo -1 módulo 27.
    casos = 0
    for d in range(1,7):
        for f in range(7-d):
            for g in range(7-d-f):
                casos += 1
                x = 26
                for k in (d,f,g):
                    t = (x << (k+1))-1
                    if t%3:
                        break
                    x = t//3
                else:
                    raise AssertionError((d,f,g))
    print('Tríos de bloques descartados', casos)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    medir(parser.parse_args().salida)
