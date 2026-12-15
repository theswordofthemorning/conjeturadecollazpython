"""Gatas y Ratón. Orden de las visitas de cuatro con extremos y total fijos."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import combinations
import json
from math import comb
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto

AQUI = Path(__file__).resolve().parent
LARGOS = (47, 49, 50, 54, 55, 57, 58, 63, 64, 65, 66, 68, 69, 70, 76, 77, 85)
NUEVOS = (64, 65, 66, 68, 69, 74, 77, 82, 85, 96, 104, 111, 112, 115, 120, 122, 123, 128, 133, 134)
RADIOS = (0, 10, 20, 30, 40, 50, 53, 54, 60, 70, 80, 90, 100, 110, 120, 125, 130, 132, 133,
          140, 150, 157, 158, 160, 175, 180, 190, 200, 225, 250, 275, 300, 325, 350, 400)


def candidatas(n):
    j, p = 85, 54
    while n > 0:
        assert 3*(1 << j) < 2*3**p and 16*3**p < 27*(1 << j)
        yield j
        if 81*3**p > 128*(1 << j):
            j, p = j+8, p+5
        else:
            j, p = j+11, p+7
        n -= 1


def partida(base):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        consulta = """SELECT resto,formula,copa FROM fase3clases
                      WHERE serie='abc_tramo_cuatro' AND indice=218 AND plazo=70"""
        datos = {int(x): (f, c) for x, f, c in db.execute(consulta)}
    assert sorted(datos) == list(range(8192))
    fechas = list(candidatas(15))
    assert fechas[-1] == 218
    grupos = defaultdict(dict)
    for x, (f, c) in sorted(datos.items()):
        dias = [85]+[k for i, k in enumerate(fechas[1:-1]) if x & (1 << i)]+[218]
        tramos = [b-a+1 for a, b in zip(dias, dias[3:])]
        prefijo = tramos[0] if tramos else 135
        mejor = min(tramos, default=135)
        assert (prefijo <= 64, mejor <= 64) == (f, c)
        grupos[len(dias)][x] = (prefijo, mejor)
    return grupos


def tramos(base):
    grupos = partida(base)
    puntos = []
    previas = set()
    for v, datos in sorted(grupos.items()):
        pendientes = {x: y for x, y in datos.items() if y[1] > 64}
        print('Visitas, patrones, pendientes y plazo máximo', v, len(datos), len(pendientes),
              max(y[1] for y in datos.values()) if v >= 4 else 'imposible')
        if v == 7:
            previas.update(pendientes)
        for serie, conjunto, longitudes in (
                ('orden_cuatro', datos, LARGOS), ('rescate_cuatro', pendientes, NUEVOS)):
            if not conjunto:
                continue
            for l in longitudes:
                codigos = [int(a <= l)+2*int(b <= l) for a, b in conjunto.values()]
                puntos.append(punto('abc_'+serie, v, l, list(conjunto), codigos))
    assert len(previas) == 105
    return puntos, previas


def encajar(bloques, m, previo=()):
    if not m:
        yield ()
        return
    for par in bloques:
        if all(i <= j for i, j in zip(previo, par)):
            for resto in encajar(bloques, m-1, par):
                yield (par,)+resto


def perfil(bloque, s):
    # Índices de los huecos unitarios y niveles interiores distintos.
    p = len(bloque)
    alturas = tuple(v-i for i, v in enumerate(bloque, 1))
    huecos = tuple(int(b == a+1) for a, b in zip((0,)+bloque, bloque+(s,)))
    niveles = tuple(int(k in alturas) for k in range(1, s-p-1))
    sitios = tuple(int(k in bloque) for k in range(1, s))
    return huecos+niveles, sitios


def conjunta():
    total = 0
    for s in range(4, 10):
        for u in range(2, s):
            bloques = list(combinations(range(1, s), u-1))
            filas = {b: perfil(b, s) for b in bloques}
            for m in range(1, 4):
                a, b = Counter(), Counter()
                for lista in encajar(bloques, m):
                    pares, sitios = zip(*(filas[k] for k in lista))
                    a[tuple(map(sum, zip(*pares)))] += 1
                    b[tuple(map(sum, zip(*sitios)))] += 1
                assert a == b
                total += a.total()
                if (s, u) in ((7, 3), (6, 3), (9, 4)):
                    print('Saltos, visitas por bloque, bloques, perfiles, máscaras',
                          s, u, m, len(a), a.total())
    print('Máscaras de la comprobación conjunta', total)


def pares(previas):
    bloques = list(combinations(range(1, 7), 2))
    ternas = list(combinations(range(1, 7), 3))
    puntos = []
    for m in range(1, 6):
        posiciones = {}
        for lista in encajar(bloques, m):
            x = sum(1 << (7*j+k-1) for j, par in enumerate(lista) for k in (*par, 7)
                    if 7*j+k < 7*m)
            p = sum(int(a == 1)+int(a+1 == b)+int(b == 6) for a, b in lista)
            q = [sum(int(k in par) for par in lista) for k in range(1, 7)]
            posiciones[x] = p, q
        if m == 2:
            assert set(posiciones) == previas
        hist = Counter(p for p, _ in posiciones.values())
        print('Bloques, máscaras, histograma de pares', m, len(posiciones),
              *(hist[k] for k in range(2*m+1)))
        limites = Counter()
        for a, b, c in ternas:
            costo = [(p, v[a-1]+v[b-1]+v[c-1]) for p, v in posiciones.values()]
            assert Counter(q for p, q in costo) == hist
            lo = min(max(p, q) for p, q in costo)
            hi = max(min(p, q) for p, q in costo)
            limites[lo, hi] += 1
            if m not in (2, 3) and (a, b, c) != (2, 3, 4):
                continue
            indice = m*1000+100*a+10*b+c
            for k in range(2*m+1):
                ys = [int(p <= k)+2*int(q <= k) for p, q in costo]
                puntos.append(punto('abc_pares_cuatro', indice, k, list(posiciones), ys))
        print('Umbrales de intersección y cobertura', m, sorted(limites.items()))
    return puntos

def distribuciones(maximo):
    bloques = list(combinations(range(1, 7), 2))
    anterior = {(1, 2): Counter({0: 1})}
    for m in range(1, maximo+1):
        actual = {}
        for a, b in bloques:
            costo = int(a == 1)+int(a+1 == b)+int(b == 6)
            cuenta = Counter()
            for (x, y), hist in anterior.items():
                if x <= a and y <= b:
                    for j, peso in hist.items():
                        cuenta[j+costo] += peso
            actual[a, b] = cuenta
        anterior = actual
        dist = sum(actual.values(), Counter())
        n = dist.total()
        assert n*(m+1)*(m+5) == 5*comb(m+5, 5)**2
        assert all(dist[k] == dist[2*m-k] for k in range(m+1))
        assert 35*sum((k-m)**2*v for k, v in dist.items()) == n*2*m*(m+6)
        libre = {k: comb(3*m, k)*comb(4*m-1, 3*m-1-k) for k in range(3*m)}
        todos = sum(libre.values())
        assert todos == comb(7*m-1, 3*m-1)
        assert sum(((7*m-1)*k-3*m*(3*m-1))**2*v for k, v in libre.items())*(7*m-2) == (
            todos*3*m*(3*m-1)*(4*m-1)*4*m)
        yield m, libre, dist


def radios():
    muestras = {}
    for m, libre, dist in distribuciones(128):
        def cuantiles(tabla, num, den):
            n = sum(tabla.values())
            radios = Counter()
            for k, v in tabla.items():
                d = abs(k*den-3*m*num)
                r = (1000*d+3*m*den-1)//(3*m*den)
                radios[r] += v
            acumulado = 0
            salida = {}
            for r, v in sorted(radios.items()):
                acumulado += v
                for tasa in (50, 90, 95):
                    if 100*acumulado >= tasa*n:
                        salida.setdefault(tasa, r)
            return salida
        f = cuantiles(libre, 3*m-1, 7*m-1)
        c = cuantiles(dist, 1, 3)
        muestras[m] = f, c
        if m in (1, 2, 3, 5, 10, 20, 32, 64, 128):
            print('Bloques, pendientes, radios sin y con condición', m, dist.total(), f, c)
    puntos = []
    for tasa in (50, 90, 95):
        for r in RADIOS:
            ys = [int(a[tasa] <= r)+2*int(b[tasa] <= r) for a, b in muestras.values()]
            puntos.append(punto('abc_radio_pares', tasa, r, list(muestras), ys))
    return puntos


def ejecutar(base):
    puntos, previas = tramos(base)
    conjunta()
    puntos.extend(pares(previas))
    puntos.extend(radios())
    for serie in sorted({v['serie'] for v in puntos}):
        grupo = [v for v in puntos if v['serie'] == serie]
        print(serie, len(grupo), len({v['indice'] for v in grupo}), sum(v['total'] for v in grupo))
    print('Puntos, votos', len(puntos), sum(v['total'] for v in puntos))
    return puntos


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    args = lector.parse_args()
    filas = ejecutar(args.base)
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                               encoding='utf-8')
