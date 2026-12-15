"""Gatas y Ratón. Fijar a la vez las dos primeras fechas de visita."""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as F
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_calendario_uno import PISO, VENTANAS, armar, union, verificar_ventanas
from control_coste import recuperar
from control_franjas import arista
from control_reinicios import paso
from control_reloj_cuatro import (MARCA, MAXIMO, MEDIO, avanzar, cruzar, fechas,
                                  firmas, retroceder, ruta, techo)
from control_rotacion_visita import ALFA, BAJA, BETA, SALIDA, SUBE, TECHO

AQUI = Path(__file__).resolve().parent
PUENTE = '101110101101101010'
CORTE = F(17 << 47, 3**32)
EXTRAS = (8, 10, 13, 16, 18, 24, 37)
FINAL = (0, 2, 59)
VENTANAS_S = [(d, F(1 << (d-4), 3**a)) for d, a in VENTANAS]


def plazo(s):
    return next(d for d, l in VENTANAS_S if l < s < l*TECHO)


def extra(g, s):
    if g in (2, 5):
        return None
    return 27 if g == 24 and s > CORTE else 19 if g in EXTRAS else 0


def fase(g):
    # Altura posible en i=h+g. La diferencia de pesos es única.
    banda = []
    for a in range(g+1):
        w = F(3**a, 1 << g)
        if w >= 1:
            break
        if MAXIMO*w > 1:
            banda.append((max(F(1), MEDIO*w), min(MEDIO, MAXIMO*w), a))
    assert len(banda) <= 1
    return banda[0] if banda else None


def prediccion(g, d, banda):
    l, h, _ = banda
    if g in (2, 5):
        return []
    partes = [(l, h, 19 if g in EXTRAS else 0)]
    if g == 24:
        partes = [(l, CORTE, 19), (CORTE, h, 27)]
        assert l < CORTE < h
    tramos = [(max(u, x), min(v, x*TECHO)) for u, v, e in partes
              for j, x in VENTANAS_S if j+e <= d]
    if g == 24 and d >= 63:
        # Comprobar también el corte en el cálculo con intervalos abiertos.
        return [(l, h)]
    return union(tramos)


def podar(tramos):
    # Conservar palabras testigo sin unir dos intervalos que sólo se tocan.
    salida = []
    for l, h, p in sorted(tramos, key=lambda x: (x[0], -x[1], x[2])):
        if salida and salida[-1][1] >= h:
            continue
        if len(salida) >= 2 and l < salida[-2][1]:
            salida.pop()
        salida.append((l, h, p))
    return salida


def desde_cuatro(previas):
    capa = {MARCA: [(MEDIO, MAXIMO, '')]}
    for g in range(1, 381):
        sig, fin = defaultdict(list), defaultdict(list)
        for k, bandas in capa.items():
            for a in (0, 1):
                j = avanzar(k, a)
                if j not in previas and j != FINAL:
                    continue
                for l, h, p in bandas:
                    x = max(F(1), l*3**a/2)
                    y = min(techo(j[0]), h*3**a/2)
                    if j[2] % 3 == 2:
                        if a == 0 and x < min(y, MEDIO):
                            fin[j[:2]].append((x, min(y, MEDIO), p+'0'))
                        x = max(MEDIO, x)
                    if x < y and j in previas:
                        sig[j].append((x, y, p+str(a)))
        capa = {k: podar(v) for k, v in sig.items()}
        yield g, {k: podar(v) for k, v in fin.items()}


def cierres(previas):
    padres = defaultdict(set)
    for z, c, _ in previas:
        for a in (0, 1):
            padres[arista(z, c, a)].add((z, c, a))
    capa = {(0, 2): [(F(1), TECHO, '1101')]}
    for d in range(4, 64):
        yield d, capa
        sig = defaultdict(list)
        for k, bandas in capa.items():
            for z, c, a in sorted(padres[k]):
                for l, h, q in bandas:
                    x = max(F(1), 2*l/3**a)
                    y = min(techo(z), 2*h/3**a)
                    if x < y:
                        sig[z, c].append((x, y, str(a)+q))
        capa = {k: podar(v) for k, v in sig.items()}


def revisar(p, q):
    # Intersección de todas las restricciones en la escala de h.
    z, c, t = MARCA
    l, h, w = MEDIO, MAXIMO, F(1)
    for j, a in enumerate(map(int, p+q), 1):
        z, c = arista(z, c, a)
        t = (3**a*t+a)*41 % 81
        assert 0 <= z <= 4 and (c > 0 or j == len(p+q) and (z, c) == (1, 0))
        w = w*3**a/2
        l, h = max(l, 1/w), min(h, techo(z)/w)
        if t % 3 == 2 and (j < len(p) or not q):
            l = max(l, MEDIO/w)
        if j == len(p) and q:
            assert t % 3 == 2
            h = min(h, MEDIO/w)
            sitio = w
    if not q:
        assert (z, c, t) == (0, 7, 28) and (l, h) == (MEDIO, MAXIMO)
        assert PISO < l*w < h*w < TECHO and w == F(3**11, 1 << 18)
        return
    assert (z, c) == (1, 0) and l < h
    return l*sitio, h*sitio


def acotar(v, capa):
    return union(t for k in v for t in cruzar(v[k], capa.get(k, [])))


def verificar():
    revisar(PUENTE, '')
    previas = firmas('Una')
    necesaria = {k+4: v for k, v in retroceder(previas, False)}
    libre = dict(retroceder(previas, True))[150]
    colas = dict(cierres(previas))
    rutas = {}
    for g, fin in desde_cuatro(previas):
        banda = fase(g)
        if not banda:
            assert not fin
            continue
        l, h, a = banda
        v = {k: union((x, y) for x, y, p in filas) for k, filas in fin.items()}
        assert acotar(v, libre) == prediccion(g, 63, banda)
        opciones = []
        for d, capa in colas.items():
            for k in sorted(fin.keys() & capa.keys()):
                for x, y, p in fin[k]:
                    assert p.count('1') == a
                    for u, w, q in capa[k]:
                        if max(x, u) < min(y, w):
                            z = max(x, u), min(y, w)
                            b, c = revisar(p, q)
                            assert b <= z[0] < z[1] <= c
                            opciones.append((*z, p, q))
            reales = union((x, y) for x, y, p, q in opciones)
            previsto = prediccion(g, d, banda)
            assert reales == previsto == acotar(v, necesaria[d]), (g, d, reales, previsto)
        if g in (2, 5):
            assert not opciones
        else:
            assert reales == [(l, h)]
            rutas[g] = opciones
    assert len(rutas) == 140 and sum(map(len, rutas.values())) == 983
    assert [g for g in range(1, 8) if fase(g)] == [2, 5]
    print('Distancias hasta 380, rutas', len(rutas), sum(map(len, rutas.values())))
    return rutas


def retornos():
    a, b = MEDIO, MAXIMO
    u, v = F(3**53, 1 << 84), F(3**147, 1 << 233)
    vistos = []
    for g in range(1, 318):
        w = F(1, 1 << g)
        while w <= a/b:
            w *= 3
        if w < b/a:
            vistos.append((g, w))
    assert vistos == [(84, u), (168, u*u), (233, v), (252, u**3), (317, u*v)]
    assert a < b/u < a/v < b and a < b*v < a*u < b


def componer(h, i, datos, rutas, largas):
    ph, s = datos[h]
    pi, altura = datos[i]
    g = i-h
    inicio = armar(h, ph, (None, None, SALIDA, ''))
    if g < 381:
        opciones = [(p, q) for l, t, p, q in rutas[g] if l < altura < t]
        p, q = min(opciones, key=lambda r: len(r[1]))
        palabra = inicio+p+q
    else:
        p, q = min(((p, q) for l, t, p, q in largas if l < altura < t),
                   key=lambda r: len(r[1]))
        v = g-18-len(p)
        a = pi-ph-11-p.count('1')
        k = 8*a-5*v
        assert min(k, a, v) >= 0
        bloques = []
        w = s*F(3**11, 1 << 18)
        for _ in range(k):
            if w*ALFA < TECHO:
                bloques.append(SUBE)
                w *= ALFA
            else:
                bloques.append(BAJA)
                w *= BETA
            assert PISO <= w < TECHO
        assert w == s*F(3**(a+11), 1 << (18+v))
        palabra = inicio+PUENTE+''.join(bloques)+p+q
    assert len(palabra) == i+plazo(altura)+extra(g, altura)
    assert palabra[:i].count('1') == pi
    return palabra


def fisica(h, i, palabra):
    n = recuperar(palabra)+(1 << len(palabra))
    x, y, u, v = n, n+1, 0, 0
    uno = cuatro = None
    for j, a in enumerate(map(int, palabra)):
        assert x != y and n <= x and 2*max(x, y) <= 17*n and x % 2 == a
        if cuatro is None:
            nivel = [x]
            for _ in range(min(4, j)):
                nivel = [2*t for t in nivel]+[(2*t-1)//3 for t in nivel if t % 3 == 2]
                if min(nivel) < n:
                    cuatro = j
                    break
        if uno is None and j and x % 3 == 2 and (2*x-1)//3 < n:
            uno = j
        if j == h:
            assert y == 3*x+11 and v == u+1 and x % 81 == 47
        u, v = u+x % 2, v+y % 2
        x, y = paso(x), paso(y)
    assert (cuatro, uno) == (h, i)
    assert n <= x == y and u == v and 2*x <= 17*n
    return n


def estudiar(datos, rutas, largas):
    estrictas = [h for h, (_, s) in datos.items() if MEDIO < s < MAXIMO]
    assert estrictas[0] == 85
    assert [i for i in range(86, 93) if datos[i][1] < MEDIO] == [87, 90]
    assert set(y-x for x, y in zip(estrictas, estrictas[1:])) == {84, 233, 317}
    juntas = [ruta(*f.split()) for f in
              (AQUI/'rutas_simultaneas.txt').read_text(encoding='utf-8').splitlines()]
    empates, libres, cercanas, pares = {}, {}, {}, {}
    muestras = {}
    for i, (_, s) in datos.items():
        if s >= MEDIO:
            continue
        d = plazo(s)
        opciones = [len(q) for _, l, t, p, q in juntas if l < s < t]
        if opciones:
            empates[i] = min(opciones)
        previas = estrictas[:bisect_left(estrictas, i)]
        for h in previas:
            g = i-h
            e = extra(g, s)
            if i <= 4096:
                pares[h, i] = e
            if e is not None and g <= 380:
                muestras.setdefault((g, e), (h, i))
            if e is not None:
                opciones.append(d+e)
        if opciones:
            libres[i] = min(opciones)
            if i >= 93:
                assert libres[i] == d+extra(i-85, s)
        if i >= 86:
            assert i in libres
        if i >= 123:
            assert libres[i] == d and extra(i-85, s) == 0
            g = i-previas[-1]
            optimo = next(i-h for h in reversed(previas) if extra(i-h, s) == 0)
            seguro = i-previas[bisect_left(previas, i-37)-1]
            assert optimo <= seguro <= 354 and seguro >= 38
            cercanas[i] = (g if g == optimo else None, optimo)
    print('Fechas y mínimos hasta 122', [(i, d) for i, d in libres.items() if i < 123])
    print('Máximo libre', max(libres.values()), [i for i in libres if libres[i] == 77])
    # Comprobar los dos lados de los umbrales de existencia, h fijo y plazo.
    posibles = [i for i, (_, s) in datos.items() if s < MEDIO]
    assert max(i for i in posibles if i not in libres) == 82
    assert [i for i in libres if i < 93] == [28, 33, 47, 52, 66, 68, 71, 74, 84, 87, 90]
    assert next(i for i in libres if i > 90) == 93
    assert max(i for i in libres if libres[i] != plazo(datos[i][1])) == 122
    assert (libres[122], plazo(datos[122][1])) == (23, 4)
    assert max(libres.values()) == 77 and [i for i in libres if libres[i] == 77] == [68, 87]
    assert [i for i, (_, g) in cercanas.items() if g == 354] == [4823, 5877, 6931, 7985]
    assert 4823 not in empates and libres[4823] == 4
    assert {g for g, _ in muestras} == set(rutas) and len(muestras) == 141
    casos = set(muestras.values()) | {(253, 277), (337, 361), (4469, 4823),
                                       (4786, 4823), (85, 4823), (85, 5877)}
    for h, i in sorted(casos):
        p = componer(h, i, datos, rutas, largas)
        fisica(h, i, p)
        if i in (109, 277, 361, 4823, 5877):
            print('Órbita h i H d', h, i, len(p), len(p)-i)
    print('Órbitas enteras comprobadas', len(casos))
    return empates, libres, cercanas, pares


def contraste(base, datos, empates):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        for tabla in ('fase3ramas', 'fase3arbol'):
            consulta = f'''SELECT cuatro,uno,MIN(indice-uno) FROM {tabla}
                           WHERE cuatro>0 AND uno>0 GROUP BY cuatro,uno'''
            filas = list(db.execute(consulta))
            totales = Counter()
            for h, i, observado in filas:
                s = datos[i][1]
                assert h <= i and s < MEDIO
                if h == i:
                    d = empates[i]
                else:
                    assert MEDIO < datos[h][1] < MAXIMO
                    d = plazo(s)+extra(i-h, s)
                assert d <= observado
                totales[h == i, d == observado] += 1
            print(tabla, 'pares distintos, por empate y mínimo alcanzado', len(filas), totales)



def tablas(empates, libres, cercanas, pares):
    puntos = []
    for b in (164, 512, 1100, 4096):
        ps = [(h, i) for h, i in pares if i <= b]
        xs = [h*(b+1)+i for h, i in ps]
        print('Pares', b, len(ps), Counter(pares[p] for p in ps))
        for t in (0, 18, 19, 26, 27):
            cod = [1 if e == 0 else 2 if e and e <= t else 0 for e in (pares[p] for p in ps)]
            puntos.append(punto('abc_coste_pareja', b, t, xs, cod))
    for b in (512, 1100, 4096, 8192):
        xs = [i for i in cercanas if i <= b]
        print('Cercanía', b, len(xs), 'máximo', max(cercanas[i][1] for i in xs))
        for t in (37, 38, 84, 121, 167, 173, 233, 269, 270, 316, 317, 353, 354):
            cod = []
            for i in xs:
                ultima, mejor = cercanas[i]
                cod.append(1 if ultima and ultima <= t else 2 if mejor <= t else 0)
            puntos.append(punto('abc_cercania_cuatro', b, t, xs, cod))
    for b in (122, 512, 1100, 4096):
        xs = [i for i in libres if i <= b]
        for t in (4, 22, 23, 41, 46, 47, 52, 55, 60, 61, 71, 74, 76, 77):
            cod = [int(i >= 93 and libres[i] <= t)+2*int(i in empates and empates[i] <= t)
                   for i in xs]
            assert all(bool(c) == (libres[i] <= t) for c, i in zip(cod, xs))
            puntos.append(punto('abc_reloj_pareja', b, t, xs, cod))
    print('Puntos, observaciones', len(puntos), sum(f['total'] for f in puntos))
    return puntos


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    args = lector.parse_args()
    retornos()
    datos = {i: (p, s) for i, p, s in fechas(8192)}
    resultados = estudiar(datos, verificar(), verificar_ventanas())
    contraste(args.base, datos, resultados[0])
    puntos = tablas(*resultados)
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in puntos),
                               encoding='utf-8')
