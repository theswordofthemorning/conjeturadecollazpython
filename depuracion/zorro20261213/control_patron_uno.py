"""Fijar las visitas puntuales de cuatro y la fecha de uno antes de la fusión."""
from argparse import ArgumentParser
from bisect import bisect_left
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import pairwise
import json
import re
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_calendario_uno import union
from control_fechas_juntas import FINAL, TECHO, VENTANAS_S, plazo
from control_franjas import arista
from control_intermedias import (ALTO, BAJO, CAMBIO, candidatos, cerrar, ganancia,
                                 propagar, visitas)
from control_reloj_cuatro import (MARCA, MAXIMO, MEDIO, avanzar, cruzar, fechas,
                                  firmas, retroceder, techo)

AQUI = Path(__file__).resolve().parent
V, W = (1, 2, 20), (1, 2, 47)
SALTOS = ((8, 5, CAMBIO, ALTO), (11, 7, MEDIO, CAMBIO))
ULTIMA = ((F(1), F(2187, 2048), 7, 4), (F(2187, 2048), F(9, 8), 10, 6),
          (F(9, 8), F(81, 64), 2, 1), (F(81, 64), F(729, 512), 5, 3),
          (F(729, 512), MEDIO, 8, 5))
EXTRAS = (0, 7, 8, 18, 19, 26, 27, 37, 38, 45, 46, 56, 57, 64, 65)
INDICES = (93, 98, 103, 109, 117, 120, 122, 125, 128, 141, 150, 160, 168, 193, 206)


def juntar(capa):
    # Los puntos de contacto no tienen denominador reducido 2^j en la fecha j.
    return {k: cerrar(v) for k, v in capa.items()}


def paso(capa, previas, construir):
    seguir, uno = defaultdict(list), defaultdict(list)
    for k, bandas in capa.items():
        for a in (0, 1):
            u = avanzar(k, a)
            if u not in previas and u != FINAL:
                continue
            t = u[-1]
            limite = techo(u[0])
            suelo = ALTO if t in (20, 47) else MEDIO if t % 3 == 2 else F(1)
            if construir:
                suelo = ganancia(t)
            for l, h in bandas:
                x, y = max(l*3**a/2, F(1)), min(h*3**a/2, limite)
                if not a and t % 3 == 2 and x < min(y, MEDIO):
                    uno[u[:2]].append((x, min(y, MEDIO)))
                if u != FINAL and max(x, suelo) < y:
                    seguir[u].append((max(x, suelo), y))
    return juntar(seguir), juntar(uno)


def omitir(capa, previas, construir):
    # Capturar todas las primeras visitas de uno estrictamente antes del
    # próximo candidato. Si se sigue, también se omite ese candidato.
    omitidas, finales = defaultdict(list), defaultdict(list)
    for g, a, l, h in SALTOS:
        f = F(3**a, 1 << g)
        actual = {k: b for k, v in capa.items()
                  if (b := cruzar(v, [(l, h), (3*l, 3*h)]))}
        for r in range(1, g+1):
            actual, uno = paso(actual, previas, construir)
            for k, bandas in uno.items():
                assert r < g
                finales[r, k].extend(bandas)
        for k, v in actual.items():
            b = cruzar(v, [(l*f, h*f), (3*l*f, 3*h*f)])
            if b:
                omitidas[k].extend(b)
    return juntar(omitidas), juntar(finales)


def cierres(previas):
    # Plazo a lo sumo d. En cualquier capa se puede usar inmediatamente 1101.
    padres = defaultdict(set)
    for z, c, _ in previas:
        for a in (0, 1):
            padres[arista(z, c, a)].add((z, c, a))
    capa = {}
    for d in range(4, 94):
        capa[0, 2] = [(F(1), TECHO)]
        yield d, capa
        sig = defaultdict(list)
        for clave, bandas in capa.items():
            for z, c, a in padres[clave]:
                for l, h in bandas:
                    sig[z, c].append((max(F(1), 2*l/3**a), min(techo(z), 2*h/3**a)))
        capa = {k: union(w) for k, w in sig.items()}


def cruzar_uno(finales, cola):
    salida = defaultdict(list)
    for (r, par), v in finales.items():
        if b := cruzar(v, cola.get(par, [])):
            salida[r].extend(b)
    return juntar(salida)


def estabilizar(capa, previas, colas, libre, construir):
    salidas = []
    for j in range(6):
        sig, finales = omitir(capa, previas, construir)
        anterior, cambios = {}, {}
        for d, cola in colas:
            actual = cruzar_uno(finales, cola)
            for r, v in actual.items():
                if v != anterior.get(r):
                    cambios[r, d] = v
            anterior = actual
        assert anterior == cruzar_uno(finales, libre)
        salidas.append(cambios)
        if capa == sig:
            assert j == (5 if construir else 3)
            assert all(t == salidas[2] for t in salidas[3:])
            print('Estable tras', j, 'omisiones, ternas', len(capa))
            return salidas[:3]
        capa = sig
    raise AssertionError('No se obtuvo cierre')


def tablas():
    previas = firmas('Una')
    base = {k: [(MEDIO if k[2] % 3 == 2 else F(1), techo(k[0]))] for k in previas}
    for _ in range(16):
        base = propagar(base, previas)
    nueve = visitas(base)
    assert len(nueve) == 9
    descarte = [(j+4, c) for j, c in retroceder(previas, False)]
    libre = dict(retroceder(previas, True))[150]
    rutas = list(cierres(previas))
    columnas = []
    for activar in (False, True):
        origen = {k: v for k, v in nueve.items() if activar or k not in (V, W)}
        amplia = estabilizar(origen, previas, descarte, libre, False)
        entrada = {k: [(MEDIO, ALTO)] for k in ((MARCA, V) if activar else (MARCA,))}
        estricta = estabilizar(entrada, previas, rutas, libre, True)
        assert amplia == estricta
        columnas.extend(estricta)
    return columnas


def coste(tabla, s, distancia):
    for (r, d), tramos in tabla.items():
        if any(l < s < h for l, h in tramos):
            assert r == distancia
            return d


def agregar(lista, l, h, valor):
    assert not lista or lista[-1][1] == l
    if lista and lista[-1][2] == valor:
        lista[-1] = lista[-1][0], h, valor
    else:
        lista.append((l, h, valor))


def cortes():
    columnas = tablas()
    extremos = {x for t in columnas for v in t.values() for p in v for x in p}
    extremos.update(x for _, u in VENTANAS_S for x in (u, u*TECHO) if 1 < x < MEDIO)
    extremos.update(x for l, h, _, _ in ULTIMA for x in (l, h))
    filas, mayor = [], 0
    for l, h in pairwise(sorted(extremos)):
        s = (l+h)/2
        r, = [r for x, y, r, _ in ULTIMA if x < s < y]
        d = plazo(s)
        v = [coste(t, s, r) for t in columnas]
        assert v[-1] == d and all(u is None or u >= d for u in v)
        assert [j for j, u in enumerate(v) if u is None] == (
            [0, 3] if r == 2 else [0] if r == 5 else [])
        mayor = max(mayor, *(u for u in v if u is not None))
        agregar(filas, l, h, tuple(u-d if u is not None else None for u in v))
    assert mayor == 69 and len(filas) == 24
    texto = (AQUI/'TablaPatron.lean').read_text(encoding='utf-8')
    lean = []
    for a, b, c, d, valores in re.findall(r'fila (\d+) (\d+) (\d+) (\d+) \[([0-9,]+)\]', texto):
        lean.append((F(int(a), int(b)), F(int(c), int(d)),
                     tuple(None if t == '99' else int(t) for t in valores.split(','))))
        assert all((2**90*3**60) % int(x) == 0 for x in (b, d))
    assert lean == filas
    return filas


def reserva(extras, bajas):
    # Índice 0 para la más reciente. El 01 ocupa las posiciones j+1 y j.
    f = [t for t in range(3) if extras[t] == 0]
    c = [j+2 for t in range(3) if extras[t+3] == 0
         for j in range(t, len(bajas)) if bajas[j]]
    return min(f, default=99), min(c, default=99)


def ultimas(filas):
    salto = MEDIO*F(2187, 2048)
    resumen = []

    def partir(l, h, w, bajas, distancias, extras):
        for s, t, g, a in ((MEDIO, BAJO, 8, 5), (BAJO, salto, 8, 5), (salto, ALTO, 11, 7)):
            x, y = max(l, s/w), min(h, t/w)
            if x >= y:
                continue
            v = bajas+[t == BAJO]
            dist = distancias+[distancias[-1]+g]
            if len(v) < 5:
                partir(x, y, w*F(1 << g, 3**a), v, dist, extras)
            else:
                k = min(reserva(extras, v))
                assert 1 <= k <= 6
                agregar(resumen, x, y, (k, dist[k-1]))

    for l, h, extras in filas:
        for s, t, r, a in ULTIMA:
            if max(l, s) < min(h, t):
                partir(max(l, s), min(h, t), F(1 << r, 3**a), [], [r], extras)
    assert max(k for l, h, (k, d) in resumen) == 6
    assert max(d for l, h, (k, d) in resumen) == 53
    texto = (AQUI/'ReservaSeis.lean').read_text(encoding='utf-8')
    lean = [(F(int(a), int(b)), F(int(c), int(d)), (int(k), int(g)))
            for k, a, b, c, d, g in re.findall(
                r'tramo (\d+) (\d+) (\d+) (\d+) (\d+), (\d+)⟩', texto)]
    assert lean == [(l, h, (r, a)) for l, h, r, a in ULTIMA]+resumen
    return resumen


def buscar(tabla, s):
    l, h, fila = tabla[bisect_left([h for l, h, fila in tabla], s)]
    assert l < s < h
    return fila


def patron(reloj, datos, x):
    # No se codifica 85. El bit de menor peso es la primera candidata libre.
    cambia = x & ~(2*x+1)
    activar = any(cambia >> j & 1 and datos[k][1] < BAJO for j, k in enumerate(reloj))
    return min(2, len(reloj)-x.bit_length()), activar


def presupuestos(fila, t, activar):
    return fila[t], fila[3+t] if activar else None


def alcanza(d, tope):
    return int(d is not None and d <= tope)


def patrones(datos, tabla, puntos):
    for serie, indices in [('patron_uno', INDICES), ('seis_uno', (150, 160, 168, 193, 206, 439))]:
        for i in indices:
            reloj = candidatos(datos, 86, i)
            m = len(reloj) if serie == 'patron_uno' else 6
            assert m <= len(reloj)
            s = datos[i][1]
            fila = buscar(tabla, s)
            xs = list(range(1 << m))
            inicio = len(reloj)-m
            plazos = [presupuestos(fila, *patron(reloj, datos, ((x+1) << inicio)-1)) for x in xs]
            print(serie, i, 'D', plazo(s), 'N', len(xs), 'excesos',
                  sorted(Counter(min((d for d in v if d is not None), default=-1)
                                 for v in plazos).items()))
            for t in EXTRAS:
                codigos = [alcanza(f, t)+2*alcanza(c, t) for f, c in plazos]
                puntos.append(punto('abc_'+serie, i, t, xs, codigos))


def anticipacion(datos, tabla, resumen, puntos):
    reloj, pares, dias = [], {}, {}
    for i, (p, s) in datos.items():
        if i <= 85:
            continue
        if MEDIO < s < ALTO:
            reloj.append(i)
        if i < 123 or s >= MEDIO:
            continue
        recientes = reloj[-6:][::-1]
        f, c = reserva(buscar(tabla, s), [datos[j][1] < BAJO for j in recientes[:5]])
        pares[i] = tuple(v if v <= len(recientes) else 99 for v in (f, c))
        dias[i] = tuple(i-recientes[v-1] if v <= len(recientes) else 99 for v in (f, c))
        assert (min(pares[i]), min(dias[i])) == buscar(resumen, s)
        if i <= 138 or i == 439:
            print('Borde', i, p, 'reserva', min(pares[i]), min(dias[i]), recientes)
    assert next(i for i in pares if min(pares[i]) == 6) == 439
    for indice in (512, 1100, 4096, 8192):
        xs = [i for i in pares if i <= indice]
        for serie, valores, topes in [
                ('reserva_uno', pares, range(7)),
                ('anticipacion_uno', dias, (0, 5, 8, 10, 21, 24, 29, 32, 34, 35, 40, 45, 52, 53))]:
            print(serie, indice, len(xs), sorted(Counter(min(valores[i]) for i in xs).items()))
            for t in topes:
                codigos = [int(valores[i][0] <= t)+2*int(valores[i][1] <= t) for i in xs]
                puntos.append(punto('abc_'+serie, indice, t, xs, codigos))


def ramas(db, datos, h):
    # Rehacer la órbita de cada prefijo hasta su primera visita de uno.
    consulta = '''SELECT resto,uno,cuatro FROM fase3ramas WHERE indice=? AND cuatro<uno'''
    vistos = defaultdict(int)
    total = 0
    for r, i, primera in db.execute(consulta, (h,)):
        assert primera == 85
        n = int(r)+(1 << h)
        x = n
        elegidas = []
        for k in range(i):
            if k >= 85 and x % 27 == 20 and 16*x < 27*n:
                elegidas.append(k)
            x = x//2 if x % 2 == 0 else (3*x+1)//2
        assert x % 3 == 2 and 2*x < 3*n and elegidas[0] == 85
        reloj = candidatos(datos, 86, i)
        codigo = sum(1 << j for j, k in enumerate(reloj) if k in elegidas)
        vistos[i] |= 1 << codigo
        total += 1
    print('Prefijos', h, total)
    return vistos


def arbol(db, datos, h):
    nodos = {k: (j, par, impar, uno, cuatro) for k, j, par, impar, uno, cuatro
             in db.execute('''SELECT nodo,nivel,par,impar,uno,cuatro FROM fase3arbol
                              WHERE indice=?''', (h,))}
    orden = {i: j for j, i in enumerate(candidatos(datos, 86, h))}
    capa = {(max(nodos), 4537745 % 81, 14): 1}
    vistos = defaultdict(int)
    for k in range(21, h):
        sig = defaultdict(int)
        for (nodo, t, p), codigos in capa.items():
            j, par, impar, uno, cuatro = nodos[nodo]
            assert k == j
            if uno:
                assert uno == k and 2*3**p < 3 << k and t % 3 == 2
                if cuatro == 85:
                    vistos[uno] |= codigos
                continue
            if k >= 85:
                a, b = ganancia(t).as_integer_ratio()
                hay = (a << k) > b*3**p
                if k == 85 and not hay:
                    continue
                if k > 85 and hay:
                    codigos <<= 1 << orden[k]
            for a, hijo in enumerate((par, impar)):
                if hijo:
                    sig[hijo, (3**a*t+a)*41 % 81, p+a] |= codigos
        capa = sig
        if not capa:
            break
    assert not capa
    return vistos


def contraste(db, datos, tabla):
    for h in (126, 145, 164, 172, 191, 210, 229, 248, 256):
        vistos = ramas(db, datos, h) if h <= 164 else arbol(db, datos, h)
        assert vistos and all(85 < i < h and datos[i][1] < MEDIO for i in vistos)
        total = exactos = 0
        for i in range(86, h):
            s = datos[i][1]
            if s >= MEDIO:
                continue
            reloj = candidatos(datos, 86, i)
            fila = buscar(tabla, s)
            codigo = vistos.get(i, 0)
            margen = h-i-plazo(s)
            assert codigo.bit_length() <= 1 << len(reloj)
            if not codigo and margen not in fila:
                continue
            # Comparar en bytes evita desplazar enteros de millones de bits por voto.
            bits = codigo.to_bytes(max(1, ((1 << len(reloj))+7)//8), 'little')
            for x in range(1 << len(reloj)):
                presente = bits[x//8] >> (x % 8) & 1
                t = min(2, len(reloj)-x.bit_length())
                if not presente and margen not in (fila[t], fila[t+3]):
                    continue
                d = fila[t+3*patron(reloj, datos, x)[1]]
                if presente:
                    assert d is not None and d <= margen
                    total += 1
                if d == margen:
                    assert presente, (h, i, x)
                    exactos += 1
        print('Histórico', h, 'pares (i,máscara)', total, 'en su mínimo', exactos)


def ejecutar(base):
    tabla = cortes()
    resumen = ultimas(tabla)
    print('Extremo inferior, seis excesos. -1 significa imposible')
    for l, h, v in tabla:
        print(l, *(t if t is not None else -1 for t in v))
    print('Extremo inferior, reserva, anticipación')
    for l, h, v in resumen:
        print(l, *v)
    datos = {i: (p, s) for i, p, s in fechas(8192)}
    assert MEDIO < datos[85][1] < MAXIMO
    puntos = []
    patrones(datos, tabla, puntos)
    anticipacion(datos, tabla, resumen, puntos)
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        contraste(db, datos, tabla)
    for serie in sorted({t['serie'] for t in puntos}):
        filas = [t for t in puntos if t['serie'] == serie]
        print(serie, len(filas), sum(t['total'] for t in filas))
    print('Puntos, votos', len(puntos), sum(t['total'] for t in puntos))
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
