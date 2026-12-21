"""Fijar el lado y la espera. Dos relojes físicos hasta un mismo punto."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path


def camino(x, cantidad):
    yield x
    for _ in range(cantidad):
        x = x//2 if not x%2 else (3*x+1)//2
        yield x


def precalculo(padres):
    datos = []
    for linea in padres.read_text().splitlines():
        r = int(linea.split()[0])
        sitios = list(camino(r, 16))
        producto = 1
        for j, z in enumerate(sitios[:-1], 1):
            producto *= 3 if z%2 else 1
            assert producto > 2**j and sitios[j] >= r
        d = next(t for t in range(9) if producto < 4*2**(16+t))
        assert producto >= 2**(17+d)
        assert 2*r*2**d <= sitios[-1] < (4*r-5)*2**d
        datos.append((r, sitios[-1], producto*9, d))
    return datos


def ensayo(datos, k, s, signo):
    cuenta = Counter()
    M = 2**(s+6)
    u0 = ((signo*2**(s+4)-3)*pow(9**k, -1, M))%M
    assert u0%4 == 1
    for r, X, A, d in datos:
        L = 2**(d+1+3*k)*M
        t = (pow(A, -1, L)*(2**d*(2*8**k*u0-5)-X))%L
        j = 16+d+3*k+5
        n = r+589824*t
        ruta = list(camino(n, j+s+2))
        x = ruta[16+d]
        u = (x+5)//(2*8**k)
        v = (9**k*u-13)//16
        assert v+1 == 2**s*((v+1) >> s)
        assert ((v+1) >> s)%4 == signo
        assert 2*n <= x and x+5 < 4*n
        assert ruta[j] == 3*v+2
        derecha = pow(3, s, 4)*signo%4 == 1
        if derecha:
            m, i, y = 4**k*u-1, 2*k+4, 9*v+8
        else:
            m, i, y = 4*8**(k-1)*u-7, 3*k+3, v
        visita = list(camino(m, i+s+2))
        assert 0 < m < n and visita[i] == y and visita[-1] == ruta[-1]
        cuenta[derecha, min(ruta[1:]) >= n] += 1
        if k >= 26:
            assert min(ruta[1:]) >= n and ruta[j] >= 4*n
    print(k, s, signo, "derecha, sin descenso y cantidad", sorted(cuenta.items()))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", type=Path, required=True)
    p.add_argument("--casos", nargs="+", required=True)
    args = p.parse_args()
    datos = precalculo(args.padres)
    print("restos", len(datos), "distintos", len(set(datos)))
    for caso in args.casos:
        k, s, signo = map(int, caso.split(","))
        if k < 3 or s < 0 or signo not in (1, 3):
            p.error("Cada caso exige k≥3, s≥0, signo 1 o 3")
        ensayo(datos, k, s, signo)
