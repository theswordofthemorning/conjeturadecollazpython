"""Clasifica preguntas de Tritonas según lo visible en base dos y tres."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from control_orden import RAMAS, par, representante, valoracion

CATEGORIAS = ('descenso', 'descartada', 'seleccion', 'solo_binaria', 'solo_ternaria', 'ambas')


def clase(f, marca, fusion):
    if f:
        return 'descenso'
    if marca is False or fusion is True:
        return 'descartada'
    if marca is None:
        return 'ambas' if fusion is None else 'solo_ternaria'
    if fusion is None:
        return 'solo_binaria'
    return 'seleccion'


def marca(x):
    a = x+1
    while a % 3 == 0:
        a = (a//3)*2
    return a % 3 == 1


def comparar(x, l, h, j):
    s, v, c = par(x, l)
    assert marca(v)
    f = representante(v, 4) < representante(x, 4)
    m = None if (x+1) % 3**j == 0 else marca(x)
    return clase(f, m, None if l+s+2 > h else c)


def directo(l, r, h, j):
    # Contar el módulo completo y contrastar las ambigüedades por extensión.
    m = (1 << h)*3**j
    inicio = next(x for x in range(r, 3 << l, 1 << l) if x % 3 == 2)
    casos = Counter()
    for x in range(inicio, m, 3 << l):
        nombre = comparar(x, l, h, j)
        casos[nombre] += 1
        if nombre not in ('solo_binaria', 'solo_ternaria', 'ambas'):
            continue
        respuestas = set()
        for t in range(36):
            a = x+t*m
            _, v, c = par(a, l)
            respuestas.add(marca(a) and not c)
        assert respuestas == {True, False}
    return casos


def distribuir(l, h, j):
    # s y k exactos o la cola de cada valoración. La última capa de s
    # reúne los casos en que queda libre la elección de la fusión.
    cuenta = Counter()
    for s in range(h-l):
        fusiones = {None: 2} if s == h-l-1 else dict.fromkeys((False, True), 1 << (h-l-s-2))
        for k in range(1, j+1):
            marcas = {None: 1} if k == j else dict.fromkeys((False, True), 3**(j-k-1))
            f = l+min(s, l-4)+max(0, k-4) <= 10
            for c, n in fusiones.items():
                for b, t in marcas.items():
                    cuenta[clase(f, b, c)] += n*t
    return cuenta


def medir(l, r, h, j):
    cuenta = distribuir(l, h, j)
    total = (1 << (h-l))*3**(j-1)
    assert sum(cuenta.values()) == total
    if (h, j) == (11, 9):
        assert cuenta == directo(l, r, h, j)
    p = Fraction(1, 1 << (h-l-1))
    q = Fraction(1, 3**(j-1))
    a = Fraction(1, 3**(18-2*l))
    b = Fraction(7, 13122) if l == 6 else Fraction(23, 8748)
    assert cuenta['solo_binaria'] == total*p*(a-q)/2
    assert cuenta['solo_ternaria'] == total*q*(1-p)/2
    assert cuenta['ambas'] == total*p*q
    assert cuenta['seleccion'] == total*(b-p*a-q+p*q)/4
    return dict(serie='orden_'+str(l), fecha='2026-12-13', bits=h, ternarias=j, total=total,
                **{nombre: cuenta[nombre] for nombre in CATEGORIAS})


def tablero(bits, ternarias):
    masas = {}
    for h in range(11, bits+1):
        for j in range(9, ternarias+1):
            filas = [medir(l, r, h, j) for l, r in RAMAS]
            total = sum(f['total'] for f in filas)
            cuentas = [sum(f[n] for f in filas) for n in CATEGORIAS]
            u = sum(cuentas[-3:])
            assert u == 10*3**(j-7)+3*2**(h-8)
            masas[h, j] = Fraction(u, total)
            if (h, j) in [(11, 9), (12, 9), (11, 10), (12, 10), (bits, ternarias)]:
                print(h, j, total, *cuentas, u, masas[h, j])
            yield from filas
    h, j = 11, 9
    camino = []
    while h <= bits and j <= ternarias:
        assert masas[h, j] == min(m for (a, b), m in masas.items() if a+b == h+j)
        camino.append((h, j))
        if 640*3**j > 2187*2**h:
            h += 1
        else:
            j += 1
    print('Mínimos a igual número de cifras', camino)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--bits', type=int, required=True)
    parser.add_argument('--ternarias', type=int, required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    if args.bits < 11 or args.ternarias < 9:
        parser.error('Se parte de once cifras binarias y nueve ternarias')
    print('h J total', *CATEGORIAS, 'indecisas masa')
    lineas = [json.dumps(f, separators=(',', ':')) for f in tablero(args.bits, args.ternarias)]
    if args.salida:
        args.salida.write_text('\n'.join(lineas)+'\n', encoding='utf-8')
