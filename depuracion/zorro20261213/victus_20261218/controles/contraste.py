"""Comprobación hacia delante independiente del cálculo hacia atrás en descensos.py."""
import csv
from collections import Counter
from pathlib import Path
from math import gcd
import argparse
import ast

BASE = Path(__file__).resolve().parents[1]
M = 589824


def paso(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def camino(x, k):
    for _ in range(k):
        x = paso(x)
    return x


def directa(h,datos):
    with (datos/'descensos.csv').open() as f:
        esperados = {(int(j), int(w)): int(n) for j, w, _, n, e in
                     list(csv.reader(f))[1:] if int(j) <= h}
    cortes = {i for i, _ in esperados}
    for peso in range(11, 17):
        # Posición 0 de la fila = número mínimo de impares aún en pie.
        u, fila, potencia, cuenta = peso, [1], 3**peso, 1
        for j in range(17, h+1):
            inicio = int(potencia < 2**j)
            # La única entrada que puede perderse es la que avanza sin impar en u.
            cuenta = 2*cuenta - inicio*fila[0]
            fila = ([] if inicio else [fila[0]]) + [x+y for x, y in zip(fila, fila[1:])] + [fila[-1]]
            if inicio:
                potencia *= 3
                u += 1
            if j in cortes:
                assert cuenta == sum(fila) == esperados[j, peso]
                assert 3**u > 2**j and len(fila) == j-16+peso-u+1
        print('Coinciden los cortes hasta', h, 'para peso', peso, flush=True)


def familias(datos):
    padres = [int(l.split()[0]) for l in (BASE.parent/'padres_tres_20261215.txt').read_text().splitlines()]
    assert len(padres) == len(set(padres)) == 6800
    traspaso = []
    for r in padres:
        x = camino(r, 16)
        if x % 3 != 2 or camino(r+M, 16)-x != 3**13:
            continue
        q = (x+1)//3
        assert 27*q < 25*r and 27*3**12 < 25*M
        a = (121664-q)*pow(3**12, -1, 131072) % 131072
        traspaso.append((r,q,a))
    assert len(traspaso) == 1570
    with (datos/'transferencia.csv').open() as f:
        assert traspaso == [tuple(map(int, r)) for r in list(csv.reader(f))[1:]]
    with (datos/'ramas_ipp.csv').open() as f:
        ramas = list(csv.DictReader(f))
    qs = []
    por_resto = Counter(r % 18 for r in padres)
    destinos = Counter()
    assert gcd(62762119218, M) == 18
    for fila in ramas:
        t = int(fila['t_mod_131072'])
        n, m = int(fila['n0']), int(fila['m0'])
        q = (191362+3**12*t) % 131072
        qs.append(q)
        destinos[m % 18] += 1
        assert n == 212383+M*t and (camino(n, 30)-1) == 4*m
        for v in (0, 1, 17):
            x = n+77309411328*v
            z = m+62762119218*v
            assert 0 < z < x
            for j in range(33):
                x = paso(x)
                assert x >= n+77309411328*v
            assert x == paso(z)
    fuente = (BASE/'controles/Ramas.lean').read_text(encoding='utf-8')
    lista = ast.literal_eval(fuente.split('def lista : List Nat :=')[1].split('set_option')[0].strip())
    assert len(qs) == len(set(qs)) == 467 and sorted(qs) == lista and 121664 in qs
    print('Se verifican las 467 posiciones de Lean y los 1570 padres admisibles.')
    print('m mod 18, filas, padres posibles de los 32768 restos de salida')
    for c, k in sorted(destinos.items()):
        print(c, k, por_resto[c])
    # El intento de trasladar la palabra inversa se atasca en el paso 17.
    d = 1670146671
    bits = []
    for _ in range(33):
        bits.append(d % 2)
        d = paso(d)
    a = 793643702//3
    assert d == 6101440214//3
    for i, bit in enumerate(reversed(bits), 1):
        if bit and a % 3 != 2:
            break
        a = (2*a-1)//3 if bit else 2*a
        d = (2*d-1)//3 if bit else 2*d
    assert (i,a,d) == (17,880831737,6771731705)
    print('Primer fallo inverso', i, a, d, 'restos módulo 3', a % 3, d % 3)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Ejecutar sin -O.')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--rapido', action='store_true')
    p.add_argument('--datos',type=Path,required=True)
    args = p.parse_args()
    familias(args.datos)
    directa(640 if args.rapido else 8192,args.datos)
