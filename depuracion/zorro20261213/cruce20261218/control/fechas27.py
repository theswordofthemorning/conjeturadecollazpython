"""Clases binarias de primera cita y auditoría del descuento por intersección.

Usa los recuentos enteros de prefijos27.cpp y cotejo27.py de Victus 3.
La prueba del paso de los conteos a densidad figura en FECHAS.md.
"""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from fractions import Fraction
from pathlib import Path

DEN = 10**12
M = 589824


def caminar(n, j):
    w = 0
    for _ in range(j):
        w += n%2
        n = (3*n+1)//2 if n%2 else n//2
    return n, w


def fila(r, b, a, s):
    # 3^s (a+1) = 3·2^s (mod 2^(s+2)). Resolver directamente en k.
    d = 1 << (s+2)
    k = ((3 << s)-3**s*(a+1))*pow(3, -s-19, d)%d
    t = b+2048*k
    n, m = r+M*t, a+3**19*k
    h = s+29
    assert 0 <= t < 2**(h-16)
    z, w = caminar(m, s)
    assert z%4 == 2 and w == s and 8*n <= 9*m < 9*n
    u = z//4
    assert caminar(n, h-2) == (3*z+2, s+18)
    assert caminar(n, h) == (3*u+2, h-11)
    assert caminar(m, h-27) == (3*u+2, h-28)
    if s == 0:
        assert 3*u+2 < n
    elif s == 1:
        assert 2*u+1 < n <= 3*u+2
    else:
        assert 2*n <= z
    return k


def controlar(padres, filas, hasta):
    lista = [int(l.split()[0]) for l in padres.read_text().splitlines()]
    assert len(lista) == len(set(lista)) == 6800
    assert hasta >= 2
    cotas = []
    cortes = Counter()
    with filas.open() as f:
        for r, fila_csv in zip(lista, DictReader(f), strict=True):
            p,b,n,x,a,c,d,q,g,u,v = map(int, fila_csv.values())
            assert r == p and 2 <= b < 2048 and n == r+M*b
            assert (x,18) == caminar(n,27) and x == 3*a+2
            assert c+d < 420000000000 and q in (0,10,14) and 0 <= u <= g
            assert v == c+d-(DEN*(g-u))//3**q
            assert 0 < 3*v < DEN
            cotas.append((v,r,b))
            cortes[q] += 1
            anteriores = set()
            for s in range(hasta+1):
                k = fila(r, b, a, s)
                assert (a+1+3**19*k) % (1 << s) == 0
                assert (a+1+3**19*k) % (2 << s) != 0
                assert not any((j, k % (4 << j)) in anteriores for j in range(s))
                anteriores.add((s,k))
            if p == 212383:
                print("Piloto",r,b,n,x,a,v,"k en orden de s",*(k for _,k in sorted(anteriores)))
    media = 1-Fraction(sum(c for c,_,_ in cotas), len(lista)*DEN)
    print("Clases comprobadas",len(lista)*(hasta+1))
    print("Cortes",sorted(cortes.items()))
    print("Cota menor y mayor de adelanto en billonésimas",min(cotas),max(cotas))
    print("Piso común de primera cita",1-Fraction(max(cotas)[0], DEN))
    print("Piso medio de primera cita",media)
    print("Suma de los pisos relativos para h>=29",media/4096)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", required=True, type=Path)
    p.add_argument("--filas", required=True, type=Path)
    p.add_argument("--hasta", required=True, type=int)
    controlar(**vars(p.parse_args()))
