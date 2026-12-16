"""Cruce de términos mínimos en −1/4 con dos relojes libres y todos los saltos."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import json


def formal(h):
    tabla = defaultdict(set)
    for bits in range(2**h):
        c = -1
        for i in range(h):
            if bits & (1 << i):
                c = 3*c+(4 << i)
        u = bits.bit_count()
        assert c % 3 and not (c+3**u) % 4 and u not in tabla[c]
        tabla[c].add(u)
    return tabla


def leer(n, h):
    pesos = [0]
    sitios = [n]
    for _ in range(h):
        pesos.append(pesos[-1]+n % 2)
        n = (3*n+1)//2 if n % 2 else n//2
        sitios.append(n)
    return sitios, pesos


def censo(h):
    tabla = formal(h)
    n = 2**h
    primero = alguno = fisico = distintos = 0
    # R^d(x) >= 9^d*x. Si 9^d > 4^h no pueden juntarse en el plazo.
    fin = 0
    while 9**(fin+1) <= 4**h:
        fin += 1
    vistos = set()
    for k in range(n, 2*n):
        x = 9*k+8
        a, p = leer(x, h)
        valores = set(a)
        u = p[-1]
        c = 4*n*a[-1]-3**u*(4*x+1)
        assert u in tabla[c] and (c, u) not in vistos
        vistos.add((c, u))
        formalizados = {(u-v)//2 for v in tabla[c] if v < u}
        assert all(2*d <= u and d <= fin for d in formalizados)
        posibles = set()
        y = x
        for d in range(1, fin+1):
            y = 9*y+2
            b, q = leer(y, h)
            coincide = p[-1] == 2*d+q[-1] and a[-1] == b[-1]
            assert coincide == (d in formalizados)
            if not valores.isdisjoint(b):
                posibles.add(d)
        assert formalizados <= posibles
        primero += int(1 in posibles)
        alguno += int(bool(formalizados))
        fisico += int(bool(posibles))
        distintos += len(posibles-formalizados)
    assert n-alguno == len(tabla)
    print(h, fin, n, primero, alguno, fisico, n-fisico, distintos)
    return dict(serie='saltos_simultaneos', fecha='2026-12-15', indice=h,
                plazo=h, total=n, formula=alguno, copa=fisico, ambas=alguno)


def ejecutar(tope, salida):
    assert 1 <= tope <= 24
    a, p = leer(1, 9)
    b, q = leer(11, 9)
    assert a[9] == b[9] == 2 and p[9] != q[9]+2
    print('Sin altura, h=9, sitios y pesos de 1 y 11', a[9], b[9], p[9], q[9])
    print('h, saltos posibles, total, primero, por fórmula, unión física, faltan, parejas extra')
    with salida.open('w', encoding='utf8') as f:
        for h in range(1, tope+1):
            print(json.dumps(censo(h), separators=(',', ':')), file=f)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--tope', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    ejecutar(**vars(p.parse_args()))
