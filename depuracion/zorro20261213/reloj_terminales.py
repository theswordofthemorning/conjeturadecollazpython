"""Conjunto de terminales y bifurcaciones por un recorrido de peso acotado."""
import argparse
from functools import lru_cache

from control_regreso_total import exigir, factor, hojas, paso


def F(a):
    r, v = factor(a+1, 2)
    return 3**r*v


def extremo(a, primero):
    coste = 0
    while a > 1:
        if primero and a % 3 == 2:
            a = (2*a-1)//3
        elif a % 4 == 1:
            a = (3*a+1)//4
            coste += 1
        elif a % 2 == 0 or F(a) % 4 == 1:
            a //= 2
            coste += 1
        elif a % 3 == 2:
            a = (2*a-1)//3
        else:
            break
    return a, coste


def recorrido(x, H):
    s, A = extremo(x, True)
    y, pares = x, 0
    for _ in range(H):
        pares += y % 2 == 0
        y = paso(y)
    t, B = extremo(y, False)
    resto = pares+B-A
    exigir(resto >= 0, (x, H, A, B, pares))
    lista, activas = [s], []
    while resto and s > 1:
        f = F(s)
        exigir(f % 36 == 27, (x, H, s))
        activas.append(f//36)
        s, coste = extremo(f//2, True)
        resto -= 1+coste
        exigir(resto >= 0, (x, H, s, resto))
        lista.append(s)
    exigir(s == t and (resto == 0 or s == 1), (x, H, lista, resto, t))
    return lista, activas, resto


@lru_cache(maxsize=131072)
def ramas(a):
    if a == 1:
        return frozenset()
    r = set()
    if a % 24 == 17:
        r.add(a//24)
    if a % 2 == 0:
        r.update(ramas(a//2))
    if a % 4 == 1:
        r.update(ramas((3*a+1)//4))
    if a % 3 == 2:
        r.update(ramas((2*a-1)//3))
    if a % 2 and F(a) % 4 == 1:
        r.update(ramas(a//2))
    return frozenset(r)


def comprobar(x, H):
    lista, activas, resto = recorrido(x, H)
    reales, usadas = set(), set()
    a = x
    for _ in range(H+1):
        reales.update(hojas(a))
        usadas.update(ramas(a))
        a = paso(a)
    exigir(set(lista) == reales and set(activas) == usadas, (x, H, lista, reales, activas, usadas))
    return len(lista), resto


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--hasta", required=True, type=int)
    p.add_argument("--plazos", required=True, nargs="+", type=int)
    args = p.parse_args()
    if args.hasta < 1 or min(args.plazos) < 0:
        p.error("dominio positivo, plazos naturales")
    for H in args.plazos:
        maximo, esperas = 0, 0
        for a in range(1, args.hasta+1):
            longitud, resto = comprobar(a, H)
            maximo = max(maximo, longitud)
            esperas += resto != 0
        print(H, args.hasta, maximo, esperas, flush=True)
    for a, H in [(1, 0), (2, 0), (5, 0), (17, 0), (3201023, 20), (2**120-1, 120)]:
        comprobar(a, H)
        print(a, H, *recorrido(a, H))


if __name__ == "__main__":
    main()
