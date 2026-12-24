"""Codex B · R339–359. Primeras parejas, cortes y corrección con signo.
El censo usa un representante t=0 por padre. Sigue después de 1.
"""
from collections import Counter
from itertools import combinations
from math import gcd
from pathlib import Path
from typing import NamedTuple
import argparse
import csv
import runpy
import sys

F = runpy.run_path(str(Path(__file__).with_name("CodexBFechaDeUnaPareja.py")))
W, T, v, camino, primera = (F[k] for k in ("W", "T", "v", "camino", "primera"))
assert __debug__ and len(W) == 6800


class Fila(NamedTuple):
    i: int
    j: int
    si: int
    sj: int
    delta: int
    m: int | None
    a: int
    b: int


def datos(x, y):
    s, f = [0], [0]
    for j, t in enumerate(y[:-1]):
        s.append(s[-1] + t % 2)
        f.append(3 ** (t % 2) * f[-1] + ((t % 2) << j))
        assert y[j+1] << (j+1) == 3 ** s[-1] * x + f[-1]
    return s, f


def fila(y, s, f, i, j):
    d = y[j]-y[i]
    a = 3 ** s[j] - (3 ** s[i] << (j-i))
    b = f[j] - (f[i] << (j-i))
    assert a % 2 and a * y[0]+b == d << j
    return Fila(i, j, s[i], s[j], d, v(d) if d else None, a, b)


def correccion(u, w):
    c = u.a*w.b - w.a*u.b
    assert u.j < w.j and u.delta and c and v(c) == u.j + u.m
    assert c+w.a*(u.delta << u.j) == u.a*(w.delta << w.j)
    return c


def por_texto(s, k):
    vistos = {}
    for j in range(k+1):
        w = s[j:j+k]
        assert len(w) == k
        if w in vistos:
            return vistos[w], j
        vistos[w] = j
    return None


def ventanas(filas):
    # Para cada grupo de cinco bastaría una franja mínima que inicie
    # en el primer j y termine justo después del quinto.
    for a, b in zip(filas, filas[4:]):
        assert 5*(b.j-a.j+1) > a.j
    for a, b in combinations(filas, 2):
        assert a.m + min(a.i,b.i) + gcd(a.j-a.i,b.j-b.i) < b.j
        correccion(a, b)
    for a, b, c in combinations(filas, 3):
        assert b.a*correccion(a,c) == c.a*correccion(a,b)+a.a*correccion(b,c)


def lista(x):
    h = x.bit_length()
    jmax = (306*h-1)//127
    y = [x]
    pos = {}
    while y[-1] not in pos:
        assert len(y) < 2000
        pos[y[-1]] = len(y)-1
        y.append(T(y[-1]))
    j = len(y)-1
    i = pos[y[-1]]
    assert y[i] == 2 and y[-2] == 1
    y += camino(y[-1], max(0, 2*jmax+2-j))[1:]
    s, f = datos(x, y[:max(j,jmax)+1])
    bits = bytes(t % 2 for t in y)
    # La lectura binaria y la comparación literal deben dar la misma
    # primera pareja. Se conserva una sola fila al estrenarse en j.
    cambios = []
    for k in range(1, jmax+2):
        u = primera(y,k)
        assert u == por_texto(bits,k)
        if u and u[1] == k and k < j:
            a = fila(y,s,f,*u)
            assert k <= a.m <= jmax and 306*a.m < 306*h+179*a.sj
            assert not primera(y,k-1)
            cambios.append(a)
        if k >= j:
            assert u == (i,j)
        elif cambios and k <= cambios[-1].m:
            assert u == cambios[-1][:2]
        else:
            assert u is None
    # Segunda comprobación sobre TODOS los índices menores que el primer
    # entero repetido, sin usar el tope binario como corte de búsqueda.
    vistos = {}
    pared = -1
    for b in range(1,j):
        libre = pared < b
        for a in range(b):
            w = v(y[b]-y[a])
            if libre and w >= b:
                vistos.setdefault(b,a)
            if w > pared:
                pared = w
    assert list(vistos.items()) == [(a.j,a.i) for a in cambios]
    assert len(cambios) <= 12+16*max(0,(h//4).bit_length()-1)
    cambios.append(fila(y,s,f,i,j))
    ventanas(cambios)
    # Todas las parejas anteriores a una primera pareja aparente,
    # también las que nunca fueron primeras.
    for w in cambios[:-1]:
        for b in range(1,w.j):
            for a in range(b):
                e = fila(y,s,f,a,b)
                assert v(correccion(e,w)) < b+w.j
    return cambios


def main(tabla):
    c, signos, pasos = Counter(), Counter(), Counter()
    maxj, maxm, maxima = (0,0), (0,0), []
    csvout = csv.writer(sys.stdout,lineterminator="\n")
    if tabla:
        csvout.writerow(["padre","t","orden","tipo","i","j","S_i","S_j","delta","m",
                         "A","B","siguiente_i","siguiente_j","C","v2_C"])
    for x in sorted(W):
        pares = lista(x)
        c[len(pares)-1] += 1
        if maxima and len(pares) > len(maxima[0][1]):
            maxima = []
        if not maxima or len(pares) == len(maxima[0][1]):
            maxima.append((x,pares))
        for n,a in enumerate(pares,1):
            if a.delta:
                signos["+" if a.delta>0 else "-"] += 1
                maxj = max(maxj,(a.j,x))
                maxm = max(maxm,(a.m,x))
                w = pares[n]
                pasos[w.j-a.j] += 1
                d = correccion(a,w)
                fin = w.i, w.j, d, v(d)
            else:
                fin = ("",)*4
            if tabla:
                csvout.writerow([x,0,n,"aparente" if a.delta else "real",*a,*fin])
    if tabla:
        return
    print("Raíz y 6800 padres, t=0. Una trayectoria por padre")
    print("Parejas aparentes por trayectoria",sorted(c.items()))
    print("Aparentes",sum(signos.values()),"por signo de la diferencia",sorted(signos.items()))
    print("Reales",sum(c.values()),"todas repiten el 2")
    print("Máximo j y mayor padre que lo alcanza",*maxj)
    print("Máximo m y mayor padre que lo alcanza",*maxm)
    print("Salto mínimo entre cambios y número de veces",min(pasos),pasos[min(pasos)])
    print("Todas las trayectorias con el máximo número de parejas aparentes")
    for x,pares in maxima:
        print(x,[(p.i,p.j,p.m) for p in pares])
    print("Ejemplos adicionales")
    for x in (91,65535,327679,maxj[1],maxm[1]):
        assert x in W
        print(x,[(p.i,p.j,p.m) for p in lista(x)])


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--tabla",action="store_true")
    main(ap.parse_args().tabla)
