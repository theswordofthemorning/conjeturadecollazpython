"""Comprueba en enteros las barreras por padre y los dos cambios de escala."""
from argparse import ArgumentParser
from collections import Counter
from decimal import Decimal, localcontext
from pathlib import Path


def porcentaje(aceptadas, todas):
    with localcontext() as contexto:
        contexto.prec = 20
        return str(Decimal(100 * aceptadas) / Decimal(todas))


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def contrastar(padres, filas):
    # Aritmética de los certificados. El último es el cociente geométrico
    # de dos bandas sucesivas de fallo del descenso rápido.
    assert 149**2980 <= 2**2831 * 55**1100 * 94**1880
    assert 94**880 <= 24**149 * 55**880
    base = 3 * 2**26
    assert 3**4961 * (base+1)**7863 < (2*base)**7863
    assert 43**43 * 400**43 <= (2*387)**43 * 27**27 * 16**16
    assert 4*387**42 < 400**42
    grupos = Counter()
    for texto in padres.read_text().splitlines():
        z = int(texto.split()[0])
        w = 0
        for _ in range(16):
            w += z%2
            z = paso(z)
        grupos[w,z%3] += 1
    assert grupos == {(11,1):1055,(11,2):1570,(12,1):715,(12,2):1750,(13,1):270,
                      (13,2):980,(14,1):60,(14,2):325,(15,1):5,(15,2):65,(16,2):5}
    peor = {16:1}
    capas = Counter({(w,r,False):c for (w,r),c in grupos.items()})
    print("bits,fecha,con_signo,global_pct,peor_sin_signo,cada_padre_pct")
    for n in range(max(filas)+1):
        j = 16+n
        den = 589824*2**n
        vivos = sum(capas.values())
        techo = sum(peor.values())
        assert vivos <= 6800*techo and techo*(1<<(n//20)) <= 24*(1<<n)
        if n in filas:
            print(n,j,vivos,porcentaje(den-vivos,den),techo,
                  porcentaje(2**n-techo,2**n),sep=",")
        for i,k in ((35,1000),(79,10000),(130,100000),(184,1000000)):
            if n in (i-1,i):
                assert (vivos*k<den) == (i==n)
        for i,k in ((195,1000),(373,1000000)):
            if n in (i-1,i):
                assert (techo*k<2**n) == (i==n)
        siguiente = Counter()
        for w,c in peor.items():
            for v in (w,w+1):
                if 149*v>94*(j+1):
                    siguiente[v] += c
        peor = siguiente
        # Admitir con signo final favorable. Si una exigencia ya no puede
        # satisfacerse por la paridad fijada, descartar esa rama entera.
        nuevo = Counter()
        for (w,r,obliga),c in capas.items():
            exige = obliga or 7863*(w-1) <= 4961*j
            for p in (0,1):
                if 7863*(w+p)<=4961*(j+1) or (r==1 and exige and not p):
                    continue
                nuevo[w+p,2 if p else 3-r,r==2 and exige] += c
        capas = nuevo


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", required=True, type=Path)
    p.add_argument("--filas", required=True, type=int, nargs="+")
    op = p.parse_args()
    assert min(op.filas)>=0
    contrastar(op.padres,set(op.filas))
