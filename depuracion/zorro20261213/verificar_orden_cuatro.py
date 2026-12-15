"""Cotejo de calendarios, tablas rectangulares y distribuciones de pares."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
import json
from math import comb, prod
from pathlib import Path
import sqlite3

AQUI = Path(__file__).resolve().parent


def calendario():
    fechas = []
    for j in range(85, 219):
        if any(3*(1 << j) < 2*3**p and 16*3**p < 27*(1 << j) for p in range(j)):
            fechas.append(j)
    assert len(fechas) == 15 and fechas[0] == 85 and fechas[-1] == 218
    listas = {}
    for x in range(8192):
        dias = [0]*134
        dias[0] = dias[-1] = 1
        for i, j in enumerate(fechas[1:-1]):
            dias[j-85] = (x >> i) & 1
        for j in range(1, len(dias)):
            dias[j] += dias[j-1]
        listas[x] = [0]+dias
    return listas


def bloques():
    # Dos filas débiles, una sobre otra. Para cada fila, enumerar multiconjuntos.
    salida = {}
    for m in range(1, 6):
        filas = list(combinations_with_replacement(range(1, 7), m))
        patrones = {}
        for f, g in product(filas, repeat=2):
            if any(a >= b for a, b in zip(f, g)):
                continue
            w = sum(1 << (j*7) for j in range(m+1))
            for j, (a, b) in enumerate(zip(f, g)):
                w |= (1 << (7*j+a)) | (1 << (7*j+b))
            patron = (w ^ (1 << (7*m))) >> 1
            patrones[patron] = (w & (w >> 1)).bit_count(), w
        assert len(patrones)*(m+1)*(m+5) == 5*comb(m+5, 5)**2
        salida[m] = patrones
    return salida


def comprobar_ternas():
    opciones = list(combinations(range(1, 7), 2))
    categorias = Counter()
    for e in combinations(range(1, 7), 3):
        tabla = {}
        for a, b in opciones:
            p = int(a == 1)+int(b == a+1)+int(b == 6)
            tabla[a, b] = p, int(a in e)+int(b in e)
        inf = int(all(q for p, q in tabla.values() if p == 0))
        sup = 3+int(any(q == 2 for p, q in tabla.values() if p == 2))
        assert all(inf <= p+q <= sup for p, q in tabla.values())
        for t in (inf, sup):
            a, b = t//2, t-t//2
            assert any(tabla[x] == (a, b) and tabla[y] == (b, a) and
                       (x[0]-y[0])*(x[1]-y[1]) >= 0 for x, y in product(opciones, repeat=2))
        categorias[inf, sup] += 1
    assert categorias == {(0, 4): 6, (0, 3): 4, (1, 4): 4, (1, 3): 6}
    print('Clasificación de ternas', sorted(categorias.items()))


def determinantales(m, p, s):
    # Evaluar dos formas del determinante de la ley conjunta con pesos distintos.
    def det(a):
        n = len(a)
        if n == 0:
            return 1
        return sum((-1)**j*t*det([r[:j]+r[j+1:] for r in a[1:]])
                   for j, t in enumerate(a[0]) if t)
    alfabeto = list(range(2, s+1))
    h = [1]+[0]*(m+p)
    e = h.copy()
    for x in alfabeto:
        for k in range(1, len(h)):
            h[k] += x*h[k-1]
        for k in range(len(e)-1, 0, -1):
            e[k] += x*e[k-1]
    alterno = det([[e[p-i+j] if p+j >= i else 0 for j in range(m)] for i in range(m)])
    assert alterno == det([[h[m-i+j] if m+j >= i else 0 for j in range(p)] for i in range(p)])
    return alterno


def conjunta():
    vistos = 0
    for s in range(4, 10):
        for u in range(2, s):
            p = u-1
            for m in range(1, 4):
                # La fila de una posición interior es una lista débil. Se
                # reparten primero los incrementos de alturas entre las filas.
                filas = list(combinations_with_replacement(range(s-u+1), m))
                def recorrer(anterior, datos):
                    nonlocal vistos
                    if len(datos) < p:
                        return sum(recorrer(f, datos+(f,)) for f in filas
                                   if all(a <= b for a, b in zip(anterior, f)))
                    vistos += 1
                    peso = 1
                    for columna in zip(*datos):
                        col = (0,)+columna+(s-u,)
                        peso *= prod(i+2 for i in range(u) if col[i] == col[i+1])
                        peso *= prod(u+1+t for t in range(1, s-u) if t in columna)
                    return peso
                assert recorrer((), ()) == determinantales(m, p, s)
    assert vistos == 78943
    print('Determinantes y valoración directa', vistos)


def umbrales():
    radios = {}
    for m in range(1, 129):
        # Cortar las tablas estrictas tras la tercera letra.
        pendientes = Counter()
        for a in range(m+1):
            for b in range(a+1):
                n = (a-b+1)*(a+2)*(b+1)//2
                v = (a-b+1)*(m-b+2)*(m-a+1)//2
                pendientes[a+b] += n*v
        assert pendientes.total()*(m+1)*(m+5) == 5*comb(m+5, 5)**2
        assert sum(k*n for k, n in pendientes.items()) == m*pendientes.total()
        assert 35*sum((k-m)**2*n for k, n in pendientes.items()) == 2*m*(m+6)*pendientes.total()
        # En la ley libre, cada par se obtiene al unir dos visitas de una misma racha.
        libre = {3*m+1-j: comb(3*m, j-1)*comb(4*m-1, j-2) for j in range(2, 3*m+2)}
        for t, hist in enumerate((libre, pendientes)):
            n = sum(hist.values())
            media = F(sum(k*v for k, v in hist.items()), n)
            datos = sorted((abs(k-media)/(3*m), v) for k, v in hist.items())
            acumulado = 0
            for d, v in datos:
                acumulado += v
                for indice in (50, 90, 95):
                    if 100*acumulado >= indice*n:
                        radios.setdefault((m, indice, t), d)
    # Integrar las dos partes de la densidad tras la sustitución t=x*u.
    def integrar(k):
        return sum(F((-1)**j*comb(k, j)*a, 2**(i+j+k+1)*(i+j+k+1))
                   for i, a in enumerate((1, -4, 4)) for j in range(k+1))
    a, b = 720*integrar(1), 720*integrar(2)
    assert (a, b) == (12, F(12, 7))
    assert 2*(a/6-a/7+b/8) == 1
    assert 2*sum(v*(F(1, k+1)-F(2, k+2)+F(1, k+3))
                 for k, v in ((5, a), (6, -a), (7, b))) == F(2, 35)
    for h in (50, 90, 95):
        def limite(r):
            x = 1-F(3*r, 1000)
            return 1-x**6*(28-24*x+3*x*x)/7
        r = next(r for r in range(334) if limite(r) >= F(h, 100))
        print('Porcentaje, primer radio límite en milésimas', h, r)
    return radios

def verificar(ruta):
    dias = calendario()
    restringidos = bloques()
    radios = umbrales()
    cuenta = Counter()
    def voto(serie, h, k, x, codigo):
        if serie in ('abc_orden_cuatro', 'abc_rescate_cuatro'):
            s = dias[x]
            assert s[-1] == h
            if serie == 'abc_rescate_cuatro':
                assert max(s[t+64]-s[t] for t in range(71)) < 4
            f = s[k] >= 4
            c = any(s[i+k]-s[i] >= 4 for i in range(135-k))
        elif serie == 'abc_pares_cuatro':
            m, r = divmod(h, 1000)
            a, b, d = map(int, str(r))
            assert 1 <= a < b < d <= 6
            pares, w = restringidos[m][x]
            lado = sum(1 << (7*j+i) for i in (a, b, d) for j in range(m))
            f, c = pares <= k, (w & lado).bit_count() <= k
        else:
            assert serie == 'abc_radio_pares'
            f, c = (radios[x, h, t] <= F(k, 1000) for t in range(2))
        assert codigo == f+2*c, (serie, h, k, x)
        cuenta[serie] += 1

    if ruta:
        with sqlite3.connect(ruta.resolve().as_uri()+'?mode=ro', uri=True) as db:
            for s in ('orden_cuatro', 'rescate_cuatro', 'pares_cuatro', 'radio_pares'):
                sql = 'SELECT indice,plazo,resto,formula+2*copa FROM fase3clases WHERE serie=?'
                for h, k, x, cod in db.execute(sql, ('abc_'+s,)):
                    voto('abc_'+s, h, k, int(x), cod)
    else:
        for linea in (AQUI/'orden_cuatro_20261214.jsonl').read_text(encoding='utf-8').splitlines():
            f = json.loads(linea)
            for cod, nombre in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
                for x in f[nombre]:
                    voto(f['serie'], f['indice'], f['plazo'], x, cod)
    print('Votos cotejados', sorted(cuenta.items()), cuenta.total())
    assert cuenta == {'abc_orden_cuatro': 17*8192, 'abc_rescate_cuatro': 20*793,
                      'abc_pares_cuatro': 153233, 'abc_radio_pares': 35*128*3}


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--lote', action='store_true')
    args = lector.parse_args()
    comprobar_ternas()
    conjunta()
    verificar(None if args.lote else args.base)
