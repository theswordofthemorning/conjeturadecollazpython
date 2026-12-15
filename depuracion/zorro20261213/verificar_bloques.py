"""Levantar cifra por cifra y revisar por paridad del último paso, con s=0."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from control_bandas_fase3 import punto
from control_salida_ocho import escribir


def avanza(n, h):
    peso = 0
    for _ in range(h):
        if n & 1:
            peso += 1
            n = 3*n+1
        n //= 2
    return n, peso


def clasificar(n, h, y, p):
    # Retroceder hasta el último impar en una operación, saltando todos
    # los pares consecutivos. El margen de la pendiente sólo aumenta
    # cuando se quita un impar. Clasificar el orden en toda la progresión.
    modulo = 9 << h
    potencial = False
    pila = [(y, 0, 0, 3**p)]
    while pila:
        b, j, w, D = pila.pop()
        if b < n and D <= modulo:
            assert b > 0 and avanza(b, j) == (y, w)
            assert D == 2**j*3**(p-w)
            return 2
        if D < modulo:
            potencial = True
        if w == p or b%3 == 0:
            continue
        pares = 0 if b%3 == 2 else 1
        while j+pares+p-w <= h+3:
            m = ((b << (pares+1))-1)//3
            pila.append((m, j+pares+1, w+1, (D//3) << (pares+1)))
            pares += 2
    return int(potencial)


def verificar(salida, pendientes, E, plazos):
    padres = sorted(json.loads(pendientes.read_text()))
    filas = {p: [] for p in plazos}
    controles = Counter()
    assert len(padres) == 6800
    archivo = salida/'bloques_s0_20261215.jsonl'
    for r, fila in zip(padres, map(json.loads, archivo.read_text().splitlines()), strict=True):
        n = r
        for i in range(4*E):
            if avanza(n, 16+i)[0]%2 != int(i%4 != 0):
                n += 9 << (16+i)
        assert fila[:5] == [r, 0, E, n, avanza(n, 16)[0]]
        if fila[-1]:
            h, y, m, j, D = fila[-1]
            z, w = avanza(m, j)
            assert z == y == avanza(n, h)[0] and 0 < m < n
            assert D == 2**j*3**(avanza(n, h)[1]+2-w) <= 9 << h
        for i in range(1, 4*E+1):
            h = 16+i
            y, w = avanza(n, h)
            F = clasificar(n, h, y, w+2)
            R = [clasificar(n, h, 3*y+a, w+3) for a in (1, 2)]
            a = y%3
            assert a in (1, 2)
            C = min(R[a-1], clasificar(n, h, (y-a)//3, w+1)) if R[a-1] else 0
            assert (F == 2) == bool(fila[5] and i >= fila[5][0])
            assert [(v == 2) for v in R] == [i in f for f in fila[6:8]]
            assert (C == 2) == (i in fila[8])
            if 1 in (F, C, *R):
                controles[i, F, C, *R] += 1
            if i in filas:
                filas[i].append(int(F == 2)+2*int(C == 2))
    print('Casos con cambio de orden posible al aumentar el índice', sorted(controles.items()))
    with (salida/'clases_bloques_20261215.jsonl').open('w') as f:
        for i, votos in filas.items():
            fila = punto('abc_bloques', E, i, padres, votos)
            fila['fecha'] = '2026-12-15'
            escribir(f, fila)
            print('Bloques, corte, códigos 0 a 3', E, i, *[votos.count(k) for k in range(4)])


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    parser.add_argument('--pendientes', type=Path, required=True)
    parser.add_argument('--bloques', type=int, required=True)
    parser.add_argument('--plazos', type=int, required=True, nargs='+')
    args = parser.parse_args()
    assert 1 <= min(args.plazos) <= max(args.plazos) <= 4*args.bloques
    verificar(args.salida, args.pendientes, args.bloques, args.plazos)
