"""Primeros bloques de un par y tres impares. Visitas por reloj y por lado."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from control_meseta import iterar
from control_rama_impar import inversas

AQUI = Path(__file__).resolve().parent
MODULO = 9 << 16


def construir(r, s, E):
    y, w = iterar(r, 16)
    k = 1 << (s+4*E)
    i = -(11*3**s*(y+1)+27*2**s)*pow(11*3**(w+s+2), -1, k) % k
    n = r+MODULO*i
    a, u = iterar(n, 16)
    q, resto = divmod(a+1, 1 << s)
    x, p = iterar(n, 16+s)
    assert u == w and p == w+s and (x+1) == 3**s*q and not resto and q%2
    assert (11*(x+1)+27) % (1 << (4*E)) == 0
    return n, x, p


def visita(n, h, y, p):
    for m, j, b in inversas(y, p, h):
        if m >= n:
            continue
        destino, peso = iterar(m, j)
        assert 0 < m and destino == y and peso <= p
        assert b == 2**j*3**(p-peso) <= 9 << h
        return (m, j, b)
    return None


def leer(r, s, E):
    n, x, p = construir(r, s, E)
    inicial = x
    anterior = 11*(x+1)+27
    centro = []
    derechos = [[], []]
    terna = []
    testigo = None
    for i in range(1, 4*E+1):
        assert x%2 == int(i%4 != 1)
        x, p = (3*x+1)//2 if x%2 else x//2, p+x%2
        if i%4 == 0:
            assert 16*(11*(x+1)+27) == 27*anterior
            anterior = 11*(x+1)+27
        h = 16+s+i
        f = visita(n, h, x, p+2)
        if f:
            centro.append(i)
            if testigo is None:
                testigo = [h, x, *f]
        for a in (1, 2):
            d = visita(n, h, 3*x+a, p+3)
            if d:
                derechos[a-1].append(i)
                if x%3 == a and visita(n, h, (x-a)//3, p+1):
                    terna.append(i)
    if s:
        assert not any([centro, *derechos, terna])
    if centro:
        assert centro == list(range(centro[0], 4*E+1))
    return [r, s, E, n, inicial, centro[:1], *derechos, terna, testigo]


def control(salida, bloques, rachas, extensos):
    padres = [json.loads(f)[0] for f in (AQUI/'vecinos_20261215.jsonl').read_text().splitlines()]
    assert len(set(padres)) == len(padres) == 6800
    for s in rachas:
        grupos = Counter()
        with (salida/f'bloques_s{s}_20261215.jsonl').open('w') as archivo:
            for r in padres:
                fila = leer(r, s, bloques)
                print(json.dumps(fila, separators=(',', ':')), file=archivo)
                grupos[tuple(tuple(l) for l in fila[5:9])] += 1
        print('Racha, bloques, padres', s, bloques, len(padres))
        print('Frecuencias de (primer F, derecho 1, derecho 2, ternas)', sorted(grupos.items()), flush=True)
    for E in extensos:
        for r in padres:
            for s in (1, 5, 353):
                n, x, w = construir(r, s, E)
                y, v = iterar(n, 16+s+4*E)
                assert v == w+3*E
                assert (11*(y+1)+27) << (4*E) == 27**E*(11*(x+1)+27)
        print('Identidad de altura y peso en todos los padres con s=1,5,353, bloques', E, flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--salida', type=Path, required=True)
    parser.add_argument('--bloques', type=int, required=True)
    parser.add_argument('--rachas', type=int, nargs='+', required=True)
    parser.add_argument('--extensos', type=int, nargs='*', default=[])
    args = parser.parse_args()
    assert args.bloques >= 1 and min(args.rachas) >= 0 and all(e >= 1 for e in args.extensos)
    control(args.salida, args.bloques, args.rachas, args.extensos)
