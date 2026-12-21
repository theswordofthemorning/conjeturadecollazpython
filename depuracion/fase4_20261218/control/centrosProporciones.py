"""Contraste por enteros centrales y todas las palabras directas de igual longitud."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def palabras(dmax):
    # A la entrada de la vuelta d se conocen T^d(a) y w_d(a), a < 2^d.
    tabla = defaultdict(set)
    filas = [(0, 0)]
    for d in range(dmax):
        otras = [(v+3**p, p) for v, p in filas]
        filas = [(paso(v), p+v%2) for v, p in filas+otras]
        for v, p in filas:
            if 3**p > 2**(d+1):
                tabla[d+1, p].add(v % 3**p)
    return tabla


def centros(dmax, p, q):
    # El primer tramo tiene precio a lo sumo (3/2)^(D-L).
    tabla = defaultdict(list)
    for r in range(1, q*3**(dmax-1)//(p*2**(dmax-1))+1, 2):
        v, w = r, 0
        for l in range(1, dmax+1):
            w += v % 2
            v = paso(v)
            if (p*r << (dmax-l)) > q*3**(dmax-l):
                break
            tabla[v, w].append((l, r))
    return tabla


def union(clases):
    # Las primeras cifras ternarias de cada clase se leen al revés
    # para representar una clase como intervalo dentro de [0,1).
    if not clases:
        return Fraction()
    alto = max(p for p, _ in clases)
    extremos = []
    for p, a in clases:
        v = 0
        for _ in range(p):
            a, b = divmod(a, 3)
            v = v*3+b
        extremos.append((v*3**(alto-p), (v+1)*3**(alto-p)))
    total = fin = 0
    for i, j in sorted(extremos):
        total += max(0, j-max(i, fin))
        fin = max(fin, j)
    return Fraction(total, 3**alto)


def contar(m, b, h, dmax, bloques, sitios, a, c):
    y, k = m, b
    clases = set()
    for i in range(h+1):
        if (a == 1 and y == 1) or (a == 3 and y == 2):
            return Fraction(1)
        if y == 1:
            k += 1
            y = 2
            continue
        for l, r in sitios[y, k]:
            for (d, p), destinos in bloques.items():
                if d+l > dmax or c*3**(p+k) < a*y << (d+l):
                    continue
                inv = pow(2**(h-i+l), -1, 3**p)
                for v in destinos:
                    clases.add((p, ((v-r)*inv) % 3**p))
        k += y % 2
        y = paso(y)
    return union(clases)


def informe():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--origenes", type=int, nargs="+", required=True)
    p.add_argument("--exponentes", type=int, nargs="+", required=True)
    p.add_argument("--fechas", type=int, nargs="+", required=True)
    p.add_argument("--reloj", type=int, required=True)
    p.add_argument("--mayoria", action="store_true")
    op = p.parse_args()
    assert not op.mayoria or min(op.origenes) > 1
    assert min(op.origenes) > 0 and min(op.exponentes) > 0
    assert min(op.fechas) >= 0 and 1 <= op.reloj <= 21
    bloques = palabras(op.reloj-1)
    a, c = (3, 4) if op.mayoria else (1, 1)
    sitios = centros(op.reloj, a, c)
    print("m,B,H,D_max,p_num,p_den")
    for m in op.origenes:
        for b in op.exponentes:
            for h in op.fechas:
                z = contar(m, b, h, op.reloj, bloques, sitios, a, c)
                print(m, b, h, op.reloj, z.numerator, z.denominator, sep=",")


if __name__ == "__main__":
    informe()
