"""Cotejo por prefijos directos e inversión racional de las dos fases."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path


def atajo(n, k):
    for _ in range(k):
        n = n//2 if n%2 == 0 else (3*n+1)//2
    return n


def directo(n):
    a = atajo(n, 3)+5
    b = atajo(n-1, 7)+1
    return next((k for k in (3, 9) if k*a == 16*b), 0)


def levantar(destino, largo):
    capa = {Fraction(destino): 0}
    for _ in range(largo):
        hijos = {}
        for x, peso in capa.items():
            hijos[2*x] = peso
            hijos[(2*x-1)/3] = peso+1
        assert len(hijos) == 2*len(capa)
        capa = hijos
    return capa


def inverso():
    mayores, menores = levantar(-5, 3), levantar(-1, 7)
    etiquetas = {}
    for raiz in sorted(mayores):
        if raiz-1 not in menores:
            continue
        resto = raiz.numerator*pow(raiz.denominator, -1, 128)%128
        factor = 3**(menores[raiz-1]-mayores[raiz])
        print("raíz", raiz, "resto", resto, "factor", factor)
        assert resto not in etiquetas
        etiquetas[resto] = factor
    return etiquetas


def v2(n):
    assert n > 0
    return (n & -n).bit_length()-1


def comprobar(fichero):
    etiquetas = inverso()
    padres = [int(fila.split()[0]) for fila in fichero.read_text().splitlines()]
    assert len(set(padres)) == len(padres) == 6800
    assert all(1<r<589824 and r%4 == 3 for r in padres)
    for n in range(1, 257):
        assert directo(n) == etiquetas.get(n%128, 0)
    assert all(directo(r) == etiquetas.get(r%128, 0) for r in padres)
    for factor in (3, 9, 0):
        grupo = [r for r in padres if directo(r) == factor]
        print("factor", factor, "padres", len(grupo))
        if not factor:
            continue
        alturas = Counter(min(16, 3+v2(atajo(r, 3)+5)) for r in grupo)
        print("fecha truncada en 16 y padres", sorted(alturas.items()))
    for i in (0, 1):
        conjunto = [r for r in padres if
                    min(3+v2(atajo(r, 3)+5), 7+v2(atajo(r-1, 7)+1)) == 15+i or
                    i == 1 and min(3+v2(atajo(r, 3)+5), 7+v2(atajo(r-1, 7)+1)) > 16]
        print("exacta 15" if i == 0 else "al menos 16", len(conjunto), *sorted(conjunto))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--padres", required=True, type=Path)
    comprobar(p.parse_args().padres)
