"""Costes de los caminos, redondeo y contraste finito del lema del círculo."""
from argparse import ArgumentParser
from collections import Counter
from itertools import pairwise
from math import lcm
from pathlib import Path

from caminos_una_clase import seguir


def vecinos(ruta):
    filas = (ruta.resolve().parent / 'raton20261212/evidencia_banda_doce.txt').read_text(
        encoding='utf8').splitlines()[:12]
    restos = set()
    consultas = pasos = 0
    for fila in filas:
        r, *camino = fila.split()
        r = int(r)
        restos.add(r)
        nodos = [tuple(map(int, s.split('v+'))) for s in camino]
        assert nodos[0] == (18, r) and nodos[-1] == (18, r+1)
        for inicio, fin in pairwise(nodos):
            pasos += 1
            (a, b), (c, d) = sorted((inicio, fin))
            if (c, d) in ((2*a, 2*b), (3*a, 3*b)):
                consultas += 1
                # 1/9 <= (av+b)/(18v+r) <= 8 desde v=1.
                assert 0 < a and 0 < b
                assert 18 <= 9*a and 18+r <= 9*(a+b)
                assert a <= 144 and a+b <= 8*(18+r)
            else:
                assert ((c, d) == (4*a, 4*b-1) or
                        (3*c, 3*d) == (4*a, 4*b-1) or
                        (2*c, 2*d) == (3*a, 3*b))
    assert restos == {r for r in range(18) if r % 3}
    assert (pasos, consultas) == (102, 43)
    return len(restos), pasos, consultas


def banda(ruta):
    filas = (ruta / 'banda_once_20261215.txt').read_text(encoding='utf8').splitlines()
    clases = []
    consultas = pasos = 0
    for fila in filas:
        a, b, via = fila.split()
        inicio = (int(a), int(b))
        clases.append(inicio)
        p = inicio
        for i in via:
            pasos += 1
            q = seguir(12, 11, p, int(i))
            assert q is not None
            if int(i) >= 6:
                consultas += 1
                x, y = min(p, q)
                assert x > 0 and x % 12 == 0 and y % 12 == 11
                assert all(u <= 4*v and v <= 12288*u for u, v in zip(inicio, (x, y)))
            p = q
        assert p == tuple(2*x for x in inicio)
    m = lcm(*(a for a, b in clases))
    assert all(0 < b <= a for a, b in clases)
    assert all(sum((i-b) % a == 0 for a, b in clases) == 1 for i in range(m))
    assert (len(clases), pasos, consultas) == (35, 757, 120)
    return len(clases), pasos, consultas


def giro(y):
    # El giro cambia de celda sólo en múltiplos de 1/3. Probar el extremo
    # izquierdo de cada subintervalo medio abierto e incluir el corte.
    x = 36*y
    pagos_d = Counter()
    pagos_h = Counter()
    for a in range(x, 2*x):
        c = a//2
        indices = {2*c, 3*c-1, 3*c, 3*c+1}
        assert min(indices) >= x and max(indices) <= 4*x
        pagos_d.update(indices)
        imagenes = set()
        for i in range(3*a, 3*a+3):
            if i < 4*x:
                b = i//2
                assert 3*c <= b <= 3*c+2
            else:
                b = i//4
                assert 3*c-1 <= 2*b <= 3*c+2
            assert x <= b < 2*x
            imagenes.add(b)
        pagos_h.update(imagenes)
    assert max(pagos_d.values()) <= 4 and max(pagos_h.values()) <= 3


def circulos(n):
    # Prueba independiente de la desigualdad con rotaciones racionales p/m.
    # Enumerar todas las funciones binarias en m celdas de igual longitud.
    casos = 0
    for m in range(2, n+1):
        for f in range(1, (1 << m)-1):
            def diferencia(p):
                g = ((f << p) % (1 << m)) | (f >> (m-p))
                return (f ^ g).bit_count()
            r = diferencia(1)//2
            masa = min(f.bit_count(), m-f.bit_count())
            for p in range(1, m):
                casos += 1
                error = diferencia(p)
                if masa > r*error:
                    assert any(min(k*p % m, -k*p % m) <= error for k in range(1, r+1))
    return casos


def main():
    p = ArgumentParser()
    p.add_argument('--ruta', required=True, type=Path)
    p.add_argument('--celdas', required=True, type=int)
    p.add_argument('--bandas', required=True, type=int)
    args = p.parse_args()
    assert args.celdas >= 2 and args.bandas > 0
    print('clases, aristas y consultas')
    print('vecinos', *vecinos(args.ruta))
    print('banda', *banda(args.ruta))
    for y in range(1, args.bandas+1):
        giro(y)
    print('redondeo y capacidad por Y de 1 a', args.bandas)
    print('parrillas hasta', args.celdas, 'celdas, pares de color y giro', circulos(args.celdas))


if __name__ == '__main__':
    main()
