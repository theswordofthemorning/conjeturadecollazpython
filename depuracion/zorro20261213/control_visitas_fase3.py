"""Cruces en los mismos orígenes de Gatas y Ratón, con dos relojes."""
from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction
import json
from pathlib import Path
import sqlite3

import control_aproximacion as cuatro
import control_fusion as fusion
import control_uno as uno
from control_bandas_fase3 import punto
from control_coste import recuperar
from control_picos import palabras, visita
from control_reinicios import paso


def rotaciones(vueltas):
    a = cuatro.ENTRADA
    b = a
    for i in range(vueltas):
        palabra = a+cuatro.SUBE+uno.SALIDA
        yield 1, i+1, uno.origen(palabra, 0), palabra
        a += cuatro.SUBE if cuatro.multiplicador(a+cuatro.SUBE) < uno.LIMITE else uno.C
        if cuatro.multiplicador(b+cuatro.PUENTE) > Fraction(25, 8):
            palabra = b+cuatro.PUENTE+cuatro.FINAL+cuatro.FUSION
            yield 2, i, cuatro.origen(palabra, 0), palabra
        palabra = b+fusion.TRAMO
        yield 3, i, fusion.entero(palabra, 3**43), palabra
        b += cuatro.SUBE if cuatro.multiplicador(b+cuatro.SUBE) < 3 else cuatro.BAJA


def tablas():
    # Inversión independiente por las 2^j clases del visitante.
    for j in range(1, 5):
        for r in range(1 << j):
            y, a = r, 0
            for _ in range(j):
                a += y % 2
                y = paso(y)
            yield j, r, y, 3**a


RESIDUOS = tuple(tablas())


def medir(n, palabra, censo):
    h = len(palabra)
    x, y, p, q = n, n+1, 0, 0
    pico = 0
    retorno = None
    fechas = {}
    for i in range(h+1):
        pico = max(pico, x, y)
        assert x >= n and (i == h) == (x == y and p == q)
        if i and retorno is None and x+1 == y and p == q:
            retorno, pico_r = i, pico
        if (censo and i <= 66) or 'afin4' not in fechas or 'afin1' not in fechas:
            t, r = divmod(n, 1 << i)
            X = x-t*3**p
            if censo and i and i <= 66 and 'afin12' not in fechas and visita(r, i, X, p) is not None:
                fechas['afin12'] = i
            if (i and p and X % 3 == 2 and 0 < (2*X-1)//3 < r and
                    2*3**(p-1) <= 1 << i):
                fechas.setdefault('afin1', i)
            for m, j, a in cuatro.antepasadas(X):
                if 0 < m < r and 1 <= j <= i and a <= p and 3**(p-a) << j <= 1 << i:
                    assert m+t*(3**(p-a) << j) < n
                    fechas.setdefault('afin4', i)
                    break
        inversas = {(j, m) for m, j, a in cuatro.antepasadas(x) if 0 < m < n}
        por_resto = set()
        for j, s, u, potencia in RESIDUOS:
            v, resto = divmod(x-u, potencia)
            if not resto and 0 < (m := s+(v << j)) < n:
                por_resto.add((j, m))
        assert inversas == por_resto
        for j, m in inversas:
            fechas.setdefault(j, i)
        if q == p+1 and y == 3*x+11 and x % 27 == 20 and 16*x-23 < 27*n:
            assert (4, (16*x-23)//27) in inversas
            fechas.setdefault('forma', i)
        if i == h:
            break
        assert int(palabra[i]) == x % 2
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
    assert 0 < retorno < h
    if censo:
        assert retorno == h-5 and 2*pico <= 17*n and fechas['afin12'] <= fechas['afin4'] < retorno
    def llega(k, plazo):
        return fechas.get(k, h+1) <= plazo
    for pos, fin in enumerate((retorno-1, h-1, h)):
        j1, j2, j3, j4 = (llega(k, fin) for k in range(1, 5))
        hay = j1 or j2 or j3 or j4
        assert not llega('afin4', fin) or hay
        yield 'visitas', pos, j1, j2 or j3 or j4
        yield 'cuatro', pos, j1 or j2 or j3, j4
        assert not llega('afin1', fin) or (llega('afin4', fin) and j1)
        yield 'afines_uno', pos, llega('afin1', fin), llega('afin4', fin)
        yield 'prefijo', pos, llega('afin4', fin), hay
        if pos == 2:
            continue
        m = pico_r if not pos else pico
        techo1 = 243*m < 2048*n+2878 if not pos else m < 12*n+8
        techo4 = 27*m < 256*n+462
        assert not techo1 or j1
        assert not techo4 or llega('forma', fin)
        yield 'margen_uno', pos, techo1, j1
        yield 'margen_cuatro', pos, techo4, hay
    if censo:
        for i in (27, 28, 35, 66):
            yield 'afines', i, llega('afin4', i), llega('afin12', i)
            yield 'forma', i, llega('forma', i), any(llega(k, i) for k in range(1, 5))


def registrar(vueltas, base, salida):
    grupos = defaultdict(dict)
    def incluir(indice, n, palabra, censo):
        for nombre, plazo, f, c in medir(n, palabra, censo):
            casos = grupos['abc_'+nombre, indice, plazo]
            assert n not in casos
            casos[n] = int(f)+2*int(c)
    for palabra in palabras(107):
        incluir(len(palabra), recuperar(palabra), palabra, True)
    subgrupos = defaultdict(list)
    for indice, i, n, palabra in rotaciones(vueltas):
        incluir(indice, n, palabra, False)
        subgrupos[indice].append((i, n))
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        control = {(h, i): (t, f) for h, i, t, f in db.execute(
            "SELECT indice,plazo,total,formula FROM fase3conteos WHERE serie='picos_vecinas'")}
    filas = []
    for (serie, indice, plazo), casos in sorted(grupos.items()):
        xs = sorted(casos)
        codigos = [casos[x] for x in xs]
        fila = punto(serie, indice, plazo, xs, codigos)
        filas.append(fila)
        a, b, c, d = (codigos.count(i) for i in range(4))
        if serie == 'abc_afines':
            assert (len(xs), c+d) == control[indice, plazo] and b == 0
        print(serie, indice, plazo, 'total, F, copa, ambas, quedan', len(xs), b+d, c+d, d, a)
    for indice, ejemplos in sorted(subgrupos.items()):
        for serie in ('abc_visitas', 'abc_prefijo', 'abc_margen_uno', 'abc_margen_cuatro'):
            for i in (0, 1):
                print('Rotación', indice, serie, i, 'vuelta y código',
                      [(v, grupos[serie,indice,i][n]) for v,n in ejemplos])
    salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                      encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--vueltas', type=int, required=True)
    parser.add_argument('--base', type=Path, required=True)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    if args.vueltas < 1:
        parser.error('Se requiere al menos una vuelta')
    registrar(args.vueltas, args.base, args.salida)
