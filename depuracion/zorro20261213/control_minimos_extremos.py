"""Primer reloj extremo forzado por resto. Dos caminos y un mismo índice."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
import json
from pathlib import Path

from control_rama_impar import inversas
from control_salida_ocho import escribir
from verificar_bloques import avanza

TOPES = {0: 34, 1: 26, 3: 42, 6: 34, 7: 23}
MODULO = 9 << 16


@cache
def exceso(w, h, H):
    """Mayor corrección permitida desde h en unidades de 1/3^(H-h)."""
    if h == H:
        return 0
    impar = 3**(H-h-1)+2*exceso(w+1, h+1, H)
    if 3**w < 2**(h+1):
        return impar
    return max(impar, 6*exceso(w, h+1, H))


def alternativa(n, x, w, h, m=None):
    for z, j, paso in inversas(x, w, h):
        if (paso < 9 << h or z < n) and (z, j) != (m, h+3):
            return True
    return False


def encuentros(n, m, x, w, y, v, h, H):
    # w y v son los pesos tras descontar dos impares al menor.
    if (w, x) == (v, y):
        yield n, m, h, x, w
        return
    if h == H or abs(w-v) > H-h:
        return
    delta = (y*3**w-x*3**v)*3**(H-h)
    if delta > 0 and delta > 3**v*exceso(w, h, H):
        return
    if delta < 0 and -delta > 3**w*exceso(v, h, H):
        return
    for a in (0, 1):
        z, k = x+3**(w+2)*a, y+3**(v+2)*a
        u, t = z%2, k%2
        if 3**min(w+u, v+t) < 2**(h+1):
            continue
        yield from encuentros(n+(9*a << h), m+(8*a << h),
                              ((1+2*u)*z+u)//2, w+u, ((1+2*t)*k+t)//2, v+t, h+1, H)


def calificar(n, m, h, x, w):
    assert h > 16 and avanza(n, h) == (x, w) and avanza(m, h+3) == (x, w+2)
    a, s = avanza(n, h-1)
    b, t = avanza(m, h+2)
    assert a%2 != b%2
    libre = not alternativa(n, a, s+2, h-1)
    unico = not alternativa(n, b, t, h-1, m)
    assert 3**w >= 1 << h
    assert (libre and unico) == (not alternativa(n, x, w+2, h, m))
    return libre, unico


def menores(n):
    for h in range(TOPES[n%9]+1):
        x, w = avanza(n, h)
        bajas = sorted((j, m) for m, j, _ in inversas(x, w+2, h) if m < n)
        if bajas:
            assert bajas[0][0] < h+3
            return h, bajas[0]
    return None


def ejecutar(ruta):
    padres = [(r, x, w) for r, x, w, _ in map(
        json.loads, (ruta/'desplazados_20261215.jsonl').read_text().splitlines())]
    assert Counter(r%9 for r, _, _ in padres) == {d: 1360 for d in TOPES}
    filas = []
    resumen = Counter()
    for r, x, w in padres:
        assert avanza(r, 16) == (x, w) and not alternativa(r, x, w+2, 16)
        assert all(3**avanza(r, i)[1] >= 2**i for i in range(17))
        if r < 378:
            print('Pequeño, primera fecha y menor reloj dentro del plazo', r, menores(r))
        d = r%9
        H = TOPES[d]
        # Un representante alto por padre conserva las clases de continuación.
        n = r+MODULO
        for c in range(-((8*H+17)//3), 8*H//3+1):
            if c%9 != d or c%4 != 3:
                continue
            m = (8*n+c)//9
            assert 9*m-8*n == c and 0 < m < n
            y, p = avanza(m, 19)
            if 8*3**p < 9*2**19 or alternativa(n, y, p, 16, m):
                continue
            assert all(8*3**avanza(m, i)[1] >= 9*2**i for i in range(1, 20))
            for N, M, h, z, u in encuentros(n, m, x+3**(w+2), w, y, p-2, 16, H):
                a, b = calificar(N, M, h, z, u)
                resumen[d, h, int(a)+2*int(b)] += 1
                filas.append([d, c, h, N, M, z, u, int(a), int(b)])
    assert len(filas) == len(set((h, n%(9 << h), c) for _, c, h, n, *_ in filas))
    with (ruta/'minimos_extremos_20261215.jsonl').open('w') as f:
        for fila in sorted(filas):
            escribir(f, fila)
    with (ruta/'cruce_minimos_extremos_20261215.jsonl').open('w') as f:
        for d, h in sorted({(d, h) for d, h, _ in resumen}):
            o, a, b, u = (resumen[d, h, i] for i in range(4))
            escribir(f, dict(serie='minimos_extremos', fecha='2026-12-15', indice=d, plazo=h,
                              total=o+a+b+u, formula=a+u, copa=b+u, ambas=u))
    print('Resto, plazo de búsqueda, casos posibles, primera fecha, clases y términos')
    for d, H in TOPES.items():
        grupo = [v for v in filas if v[0] == d]
        si = [v for v in grupo if v[-2:] == [1, 1]]
        assert si and min(v[2] for v in si) == H
        print(d, H, len(grupo), H, len(si), sorted({v[1] for v in si}))
    print('Coincidencias por filtros (libre el origen, único el visitante)',
          dict(Counter(tuple(f[-2:]) for f in filas)))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', required=True, type=Path)
    ejecutar(parser.parse_args().ruta)
