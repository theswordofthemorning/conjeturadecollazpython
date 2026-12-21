"""Salida del prefijo de unos por casa, con las marcas globales de 16 y 30."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import csv


def leer(archivo):
    with archivo.open() as f:
        for fila in csv.DictReader(f):
            yield tuple(map(int,fila.values()))


def contar(unos, anteriores):
    casa = {r:(t,m1) for r,_,_,t,_,_,_,m1 in leer(anteriores)}
    vistos = set()
    totales = Counter()
    menor = None
    altas = 0
    for r,w,t,k,c,m0,m1 in leer(unos):
        assert r in casa and r not in vistos
        vistos.add(r)
        assert k == w+14 and c == 728 and 0 < m1 <= 3**14
        assert 0 <= t < 2**14 and t != casa[r][0]
        x = r+589824*t
        peso = 0
        for j in range(30):
            if j == 16:
                assert w == peso and (x+1)%2**14 == 0
            if j>=16:
                assert x%2
            peso += x%2
            x = x//2 if x%2==0 else (3*x+1)//2
        assert x%729 == c and peso == k
        if m0:
            altas += 1
        totales[w] += m1
        if menor is None or (m1,r) < menor:
            menor=m1,r
    assert len(vistos)==len(casa)==6800
    print("Casas con margen derecho",len(vistos),"también con izquierdo",altas)
    print("Peso en 16, masa por derecha",sorted(totales.items()))
    print("Suma por derecha",sum(totales.values()),"mínimo por casa y resto",menor)


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--unos",type=Path,required=True)
    p.add_argument("--anteriores",type=Path,required=True)
    contar(**vars(p.parse_args()))
