"""Masa inicial que garantiza continuaciones fuera de las dos imitaciones."""
from argparse import ArgumentParser
from collections import Counter
import csv
from math import comb
from pathlib import Path


def registros(ruta):
    with ruta.open() as f:
        for fila in csv.DictReader(f):
            yield {k:int(v) for k,v in fila.items()}


def contar(m30, per30, continuaciones, entradas):
    tabla = {(a["c"], a["s"]):a for a in registros(continuaciones)}
    perdidas = Counter()
    vivos = {}
    for fila in registros(per30):
        w,c,s,n = fila.values()
        if not n:
            continue
        k = tabla[c,s]["w"+str(w)]
        if k == 0:
            perdidas[w,s] += n
        else:
            vivos[w,s] = min(vivos.get((w,s),2**16),k)
    print("Pares de peso y signo con una celda ocupada sin continuación",sorted(perdidas.items()))
    print("Menor número positivo de continuaciones",min(vivos.values()))
    assert set(perdidas) == {(20,0)}
    fuera = {a["r"] for a in registros(entradas) if a["m1"]==0}
    assert len(fuera)==670
    peores = {}
    peor = {}
    casas = total = 0
    for a in registros(m30):
        r = a["r"]
        x, w = r, 0
        for _ in range(16):
            w += x%2
            x = x//2 if x%2==0 else (3*x+1)//2
        # Una terminación de t para las entradas de ciudad. Las cinco
        # casas tienen además k=3 y k≥4 de la segunda imitación.
        omitidas = 3 if r%65536==15775 else 1
        margen = a["con7"] - (comb(14,20-w)+2*omitidas)*3**14
        assert margen>0
        casas += 1
        total += margen
        par = margen,r
        grupo = r in fuera
        peores[w]=min(peores.get(w,par),par)
        peor[grupo]=min(peor.get(grupo,par),par)
    assert casas==6800
    print("Mínimos por peso en 16",sorted(peores.items()))
    print("Mínimos entre las que aportaban y las que faltaban",sorted(peor.items()))
    print("Casas con margen",casas,"total",total)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("m30","per30","continuaciones","entradas"):
        p.add_argument("--"+nombre,type=Path,required=True)
    contar(**vars(p.parse_args()))
