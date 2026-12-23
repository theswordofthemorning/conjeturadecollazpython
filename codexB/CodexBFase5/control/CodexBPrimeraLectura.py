"""Censo exacto de radios 0, 1 y ≥2 en P_r(0) y verificación de testigos."""
import argparse
import csv
from collections import Counter
from functools import lru_cache
import io
from pathlib import Path
import runpy
import subprocess
import sys
from tempfile import TemporaryDirectory

AQUI = Path(__file__).resolve().parent
EV = AQUI.parent / 'evidencia'
R = runpy.run_path(str(AQUI / 'CodexBRelevos.py'))
T, W, M, traza, entradas = (R[k] for k in ('T', 'W', 'M', 'traza', 'entradas'))


def cuenta():
    with TemporaryDirectory(prefix='CodexB-R127-') as d:
        exe = Path(d) / 'lector'
        subprocess.run(['g++', '-std=c++17', '-O3', '-Wall', '-Wextra', '-Werror',
                        str(AQUI / 'CodexBPrimeraLectura.cpp'), '-o', str(exe)], check=True)
        return subprocess.check_output([str(exe), str(R['FUENTE'])])


def precio(v, i, j, x):
    s, p = traza(v, j)
    z, q = traza(x, i)
    assert s == z and v % M in W and 0 <= i <= 45 and 0 <= j <= 45
    return (j-i, p-q)


def mayor(u, v):
    i, j = u
    a, b = v
    return (1 << max(0, i-a)) * 3**max(0, b-j) > (1 << max(0, a-i)) * 3**max(0, j-b)


def orbita(x):
    for _ in range(91):
        yield x
        x = T(x)


def consulta(texto):
    return [{k: int(v) for k, v in d.items()} for d in csv.DictReader(io.StringIO(texto))]


@lru_cache(4096)
def llegadas(z):
    return tuple(entradas(z))


def verifica(f, pares, destinos, completo):
    x = f['x']
    o = list(orbita(x))
    v = set(o[:46])
    a, b = f['a'], f['b']
    assert x in W and 45 <= f['alcance'] <= 90
    h = next((i for i in range(f['alcance']+1) if o[i] in o[:i]), -1)
    assert h == f['vuelta'] and (h != -1) == bool(f['conflicto_centro'] or f['conflicto_borde'])
    assert f['bajada_90'] == next((i for i, z in enumerate(o) if z < x), 0)
    if a:
        ca = precio(a, f['ia'], f['ja'], x)
        cb = precio(b, f['ib'], f['jb'], x)
        assert a < b and mayor(ca, cb) and max(f['ia'], f['ib']) == f['fecha_par']
    else:
        assert b == 0 and f['fecha_par'] == -1
    # El catálogo R119 procede de una búsqueda distinta, sin el centro x.
    aqui = {u for u, t in destinos.items() if not t.isdisjoint(v)}
    directa = any(r in aqui and s in aqui for r, s in pares)
    assert directa == bool(f['arista_estricta'])
    truncado = 0 if len(v) < 46 else (1 if h >= 0 or a else 2)
    assert f['minimo_truncado'] == truncado
    solo_par = h < 0 and not directa and bool(a)
    if completo or solo_par:
        # Segunda búsqueda, en Python desde los sitios. Se ordenan
        # todos los vértices después de reunir todas las citas.
        etiquetas = {}
        n, alcance, conflicto = 0, 45, False
        for i, z in enumerate(o[:46]):
            for j, y in llegadas(z):
                n += 1
                alcance = max(alcance, i+45-j)
                c = precio(y, i, j, x)
                if etiquetas.setdefault(y, c) != c:
                    conflicto = True
        assert (n, len(etiquetas), alcance) == (f['citas'], f['vertices'], f['alcance'])
        assert conflicto == bool(f['conflicto_centro'])
        assert aqui == etiquetas.keys() & destinos.keys()
        if not conflicto:
            t = sorted(etiquetas.items())
            assert any(mayor(u[1], v[1]) for u, v in zip(t, t[1:])) == bool(a)
    return solo_par


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--tabla', action='store_true')
    p.add_argument('--todos', action='store_true', help='repite en Python la búsqueda de todos los centros')
    a = p.parse_args()
    if a.tabla:
        sys.stdout.buffer.write(cuenta())
        return
    filas = consulta((EV / 'CodexBPrimeraLectura.csv').read_text())
    assert len(filas) == len(W) and {f['x'] for f in filas} == W
    cat = consulta((EV / 'CodexBInversiones45.csv').read_text())
    pares = {(d['a'], d['b']) for d in cat if d['a'] < d['b']}
    assert len(pares) == 41
    destinos = {x: set(list(orbita(x))[:46]) for x in {v for t in pares for v in t}}
    especiales = [f for f in filas if verifica(f, pares, destinos, a.todos)]
    print('Centros P_r(0)', len(filas), 'vértices con multiplicidad', sum(f['vertices'] for f in filas))
    print('Citas con multiplicidad', sum(f['citas'] for f in filas))
    print('Radio 0, 1, ≥2', sorted(Counter(f['minimo_truncado'] for f in filas).items()))
    print('Verificación por separado de los pares estrictos de R119', len(pares))
    print('Radio 1 con repetición visible', sum(f['minimo_truncado'] == 1 and f['vuelta'] >= 0 for f in filas))
    print('Radio 1 sin repetición ni arista invertida directa, dos ramas', len(especiales))
    print('Menor centro identificado así', min(especiales, key=lambda d: d['x']))
    if a.todos:
        print('Revisión independiente de vértices, citas, alcance y conflictos del centro', len(filas))


if __name__ == '__main__':
    principal()
