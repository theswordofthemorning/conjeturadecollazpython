"""Cruzar los pesos posibles de un término con todos los encuentros efectivos."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import json


def formal(z, d):
    tabla = defaultdict(set)
    for bits in range(2**d):
        c = z
        for i in range(d):
            if bits & (1 << i):
                c = 3*c+(1 << i)
        u = bits.bit_count()
        assert u not in tabla[c]
        tabla[c].add(u)
    return tabla


def camino(n, d):
    assert n > 0
    u = 0
    for _ in range(d):
        if n % 2:
            n = (3*n+1)//2
            u += 1
        else:
            n //= 2
    return n, u


def comparar(g, d):
    tabla = formal(-g, d)
    total = 2**d
    primero = alguno = 0
    vistos = set()
    for q in range(g+1, g+1+total):
        w = 3**d*q
        x, u = camino(w-g, d)
        c = total*x-3**u*w
        assert u in tabla[c] and (u, c) not in vistos
        vistos.add((u, c))
        encuentros = set()
        for k in range(1, d+1):
            w //= 3
            y, v = camino(w-g, d)
            if x == y and u+k == v:
                encuentros.add(k)
        assert encuentros == {v-u for v in tabla[c] if v > u}
        primero += int(1 in encuentros)
        alguno += int(bool(encuentros))
    assert total-alguno == len(tabla)
    print(g, d, total, primero, alguno, len(tabla))
    return dict(serie='terminos_salidas', fecha='2026-12-15', indice=g, plazo=d,
                total=total, formula=primero, copa=alguno, ambas=primero)


def ejecutar(referencias, tope, salida):
    assert 1 <= tope <= 22 and all(g > 0 for g in referencias)
    print('g, d, palabras, un nivel, todos los niveles, términos distintos')
    with salida.open('w', encoding='utf8') as f:
        for g in referencias:
            for d in range(1, tope+1):
                print(json.dumps(comparar(g, d), separators=(',', ':')), file=f)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--referencias', type=int, nargs='+', required=True)
    p.add_argument('--tope', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    ejecutar(**vars(p.parse_args()))
