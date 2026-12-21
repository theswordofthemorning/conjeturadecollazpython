"""Entradas al tramo de −5 en cada padre, sin pedir un vecino sincronizado."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path


def trayectoria(n, pasos):
    w = 0
    menor = False
    x = n
    for _ in range(pasos):
        w += x%2
        x = (3*x+1)//2 if x%2 else x//2
        menor |= x<n
    return x, w, menor


def entrada(r, k):
    X, w, _ = trayectoria(r, 16)
    d = max(0, (3**w).bit_length()-18)
    while 3**w >= 2**(18+d):
        d += 1
    u0 = 5 if k%2 else 13
    bits = d+3*k+5
    M = 2**bits
    t = ((2**d*(2*8**k*u0-5)-X)*pow(3**(w+2), -1, M))%M
    return X, w, d, t, M


def comprobar(padres, vueltas, indices):
    for k in vueltas:
        cuenta = Counter()
        total = 0
        antes = 0
        con_margen = 0
        for fila in padres.read_text().splitlines():
            r = int(fila.split()[0])
            X, w, d, t, M = entrada(r, k)
            cuenta[w, d] += 1
            con_margen += X+5*2**d < 4*r*2**d
            for i in indices:
                n = r+589824*(t+i*M)
                x = trayectoria(n, 16+d)[0]
                assert X+3**(w+2)*(t+i*M) == 2**d*x
                u = (x+5)//(2*8**k)
                assert x+5 == 2*8**k*u < 4*n
                a = (9**k*u-5)//4
                assert a%4 == 2 and 4*a+5 == 9**k*u
                j = 16+d+3*k+3
                y, _, bajo = trayectoria(n, j+2)
                v = a//4
                assert y == 3*v+2
                m = 4**k*u-1
                l = 4*8**(k-1)*u-7
                assert 0 < m < n and 0 < l < n
                assert trayectoria(m, 2*k+4)[0] == 9*v+8
                assert trayectoria(l, 3*k+3)[0] == v
                s = ((v+1) & -(v+1)).bit_length()-1
                centro = trayectoria(y, s+2)[0]
                assert centro in {trayectoria(v, s+2)[0], trayectoria(9*v+8, s+2)[0]}
                total += 1
                antes += not bajo
        print("k", k, "márgenes", con_margen, "casos", total, "sin descenso hasta el centro", antes)
        print("peso, divisiones y cantidad", sorted(cuenta.items()))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--vueltas", nargs="+", type=int, required=True)
    p.add_argument("--indices", nargs="+", type=int, required=True)
    args = p.parse_args()
    if min(args.indices) < 0 or min(args.vueltas) < 3:
        p.error("Revisar dominio")
    comprobar(args.padres, args.vueltas, args.indices)
