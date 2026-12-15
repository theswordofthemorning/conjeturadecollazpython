"""Control directo por propagación de las probabilidades de primer paso a una altura."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from pathlib import Path

from control_peso_en_pie import bits
from verificar_bloques import avanza


@cache
def llegan(h, w, g, v, plazo):
    assert 2**h <= 3**w and 2**g <= 3**v
    frontera = Counter({w: 1})
    total = 0
    for i in range(plazo+1):
        nueva = Counter()
        for peso, cuenta in frontera.items():
            if (3**peso << g) >= (3**v << (h+i)):
                total += cuenta << (plazo-i)
            elif 3**peso >= 1 << (h+i):
                nueva[peso] += cuenta
                nueva[peso+1] += cuenta
        frontera = nueva
    assert 0 <= total <= 1 << plazo
    return total


def por_padre(ruta, plazo):
    cotas = {}
    for r, w, fila in map(json.loads, (ruta/'fraccion_en_pie_20261215.jsonl').read_text().splitlines()):
        valor = 0
        for d, (m, t) in enumerate(fila):
            assert int(t, 16) == 0
            for s in bits(int(m, 16)):
                valor += llegan(16+d, w+s.bit_count(), 16, w, plazo) << (9-d)
        cotas[r] = Fraction(valor, 1 << (9+plazo))
    assert len(cotas) == 6800 and min(cotas.values()) >= Fraction(1, 2**22)
    minimo = min(cotas.values())
    print('Cota uniforme con recuperación en cada padre', minimo)
    print('Padres que dan la menor cota', sorted(r for r in cotas if cotas[r] == minimo))
    print('Al menos una de cada', -(-1//minimo))
    costes = Counter()
    for r, h, n, m, j, x, b, i in map(json.loads, (ruta/'enlace_previo_20261215.jsonl').read_text().splitlines()):
        assert not i and 0 < m < n and n % 589824 == r
        d = h-16
        v = avanza(n, h)[1]-avanza(n, 16)[1]
        t = 0
        while 3**(v+t) < 1 << (d+t):
            t += 1
        costes[d+t] += 1
    assert max(costes) == 22
    print('Exponente de la primera visita y una sola racha', sorted(costes.items()))


def ejecutar(ruta, plazo):
    por_padre(ruta, plazo)
    vivas = Counter()
    enlaces = Counter()
    for h, s, v, c, e in map(json.loads, (ruta/'peso_en_pie_20261215.jsonl').read_text().splitlines()):
        if h == 25:
            vivas[v] += c
            enlaces[v] += e
    saldo = {v: 25*enlaces[v]-vivas[v] for v in vivas}
    print('Peso de partida, objetivo, A, B, llegadas entre', 1 << plazo)
    # A ramas de peso i garantizan lo que B de peso j en todo horizonte.
    for i, j, a, b in [(16, 19, 3894366, 51865), (16, 20, 550239, 2442),
                       (17, 20, 1642162, 40908), (17, 21, 538243, 4420),
                       (18, 21, 156472, 4540), (18, 22, 95028, 905),
                       (18, 23, 22918, 70), (18, 24, 119069, 115),
                       (18, 25, 16754, 5)]:
        c = llegan(25, i, 25, j, plazo)
        print(i, j, a, b, c)
        assert a*c >= b << plazo
        saldo[i] -= a
        saldo[j] += b
    print('Saldo tras las nueve comparaciones', sorted(saldo.items()))
    assert min(saldo.values()) >= 0
    for h in range(25, 257):
        assert sum(vivas.values()) <= 25*sum(enlaces.values())
        if h in (25, 27, 32, 64, 128, 256):
            print('H, sin bajar, con F hasta 25', h, sum(vivas.values()), sum(enlaces.values()))
        for tabla in [vivas, enlaces]:
            nueva = Counter()
            for w, c in tabla.items():
                nueva[w+1] += c
                if 3**w >= 1 << (h+1):
                    nueva[w] += c
            tabla.clear()
            tabla.update(nueva)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    parser.add_argument('--plazo', type=int, required=True)
    args = parser.parse_args()
    ejecutar(args.ruta, args.plazo)
