"""Precio al segundo cambio de diferencia, desde una diferencia par.

Control por los valores físicos de dos trayectorias. No usa el árbol de
desplazamientos de la demostración Lean. Se promedian 64 palabras por celda.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import writer
from pathlib import Path


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def precio(x, y, g):
    # Tras un primer cambio hay cuatro oportunidades y una última
    # consulta. Si no cambia otra vez se paga el máximo 5.
    g += y%2 - x%2
    x, y = paso(x), paso(y)
    for _ in range(5):
        if x%2 != y%2:
            k = g+y%2-x%2
            assert k%2 == 0
            d = (paso(y)-pow(3,k,16)*paso(x))%16
            if d%8 == 0 and k%4:
                return 4
            return (d & -d).bit_length()-1 if d else 5
        x, y = paso(x), paso(y)
    return 5


def tabla(niveles, residuos, salida):
    assert niveles == 128 and residuos == 512
    vistos = set()
    maximo = 0
    with salida.open("w") as f:
        w = writer(f,lineterminator="\n")
        w.writerow(["k", "a_mod1024", "maximo_sobre_64", "d", "casos_max", "suma"])
        for i in range(niveles):
            g = 2*i+2
            a = 3**(g-2)%1024
            assert a%8 == 1 and a not in vistos
            vistos.add(a)
            t = 3**g
            valores = [(sum(precio(x,t*x+d,g) for x in range(64)),d)
                       for d in range(1,2*residuos,2)]
            m, d = max(valores)
            c = Counter(v for v,_ in valores)
            w.writerow([g,a,m,d,c[m],sum(v for v,_ in valores)])
            maximo = max(maximo,m)
    assert vistos == set(range(1,1024,8)) and maximo == 150
    print(niveles*residuos, "casillas,", niveles*residuos*64, "palabras. Máximo", maximo, "/ 64")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--niveles", required=True, type=int)
    p.add_argument("--residuos", required=True, type=int)
    p.add_argument("--salida", required=True, type=Path)
    tabla(**vars(p.parse_args()))
