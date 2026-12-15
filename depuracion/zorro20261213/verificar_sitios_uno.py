"""Verificación por proyecciones de palabras y búsqueda de fusiones paso a paso."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from functools import lru_cache
import json
from math import comb
from pathlib import Path
import sqlite3

from verificar_patron_uno import recorrer

AQUI = Path(__file__).resolve().parent
NUNCA = 99999


def cuantificar(m, validos):
    # La tabla de verdad tiene 2^m bits. Cada permutación invierte una cifra.
    total = 1 << m
    todos = (1 << total)-1
    or_total, y_total = [validos], [validos]
    for j in range(m):
        salto = 1 << j
        bajos = todos//((1 << salto)+1)
        for x in range(salto):
            v = or_total[x]
            copia = ((v & bajos) << salto) | ((v >> salto) & bajos)
            or_total.append(v | copia)
            w = y_total[x]
            copia = ((w & bajos) << salto) | ((w >> salto) & bajos)
            y_total.append(w & copia)
    resultado = []
    for x in range(total):
        despues = or_total[x] == todos
        antes = y_total[total-1-x] != 0
        assert antes == despues
        resultado.append(antes)
    return resultado


def por_palabra(reloj, minimos, puntos, cuentas):
    m = len(reloj)
    xs = range(1 << m)
    bajos = [b for k, b in reloj]
    vistos = {}
    for t in sorted(puntos['sitios_uno']):
        aciertos = [x for x, d in enumerate(minimos) if d <= t]
        limite = sum(1 << x for x in aciertos)
        if limite not in vistos:
            vistos[limite] = cuantificar(m, limite)
        ganan = vistos[limite]
        assert aciertos
        a = next((j for j in range(3) if minimos[(1 << (m-j))-1] <= t), 3)
        b = min(m-x.bit_length() for x in aciertos)
        n = m-b
        for x in xs:
            f = c = False
            if x >> n == (1 << b)-1:
                f = a <= 2 and x >> (m-a) == (1 << a)-1
                if a != b:
                    f |= any(bajos[j] and ((x >> (j-1)) & 3) == 3 for j in range(1, n))
                    c = any(bajos[j] and bajos[j-1] and ((x >> (j-2)) & 5) == 5
                            for j in range(2, n))
                    if a != 3:
                        c |= any(x >> j & 1 and all(bajos[j+1:n]) for j in range(n-1))
            assert ganan[x] == (f or c)
            assert puntos['sitios_uno'][t][x] == f+2*c
            cuentas['sitios_uno'] += 1
            if 'patron_reserva' in puntos:
                assert puntos['patron_reserva'][t][x] == (minimos[x] <= t)+2*ganan[x]
                cuentas['patron_reserva'] += 1
    # Distancia Hamming por relajación en cada coordenada del cubo.
    d = [0 if x == 0 else NUNCA for x in minimos]
    b = min(m-x.bit_length() for x in xs if d[x] == 0)
    fin = (1 << (m-b-1))-1
    if d[fin] == 0:
        objetivo = ((1 << m)-1) ^ fin
        valor = 0
    else:
        j = max(k for k in range(1, m-b) if bajos[k])
        objetivo = (((1 << b)-1) << (m-b)) | (3 << (j-1))
        valor = 1 << j
    for j in range(m):
        d = [min(v, d[x ^ (1 << j)]+1) for x, v in enumerate(d)]
    for x in xs:
        precio = ((x & objetivo) ^ valor).bit_count()
        for t in range(5):
            assert puntos['distancia_uno'][t][x] == (precio <= t)+2*(d[x] <= t)
            cuentas['distancia_uno'] += 1
    return max(d)


def producto(a, b):
    return [sum(a[j]*b[i-j] for j in range(i+1)) for i in range(35)]


@lru_cache(None)
def medianas(u, v, w):
    # (1+z)^u (1+2z)^v. Para bloques triples se admite el par
    # de extremos en el recuento de los fallos de la regla contigua.
    n = u+2*v+3*w
    base = producto([comb(u, k) for k in range(35)], [comb(v, k) << k for k in range(35)])
    tres = [1, 3*w]
    for j in range(2, 35):
        num = 3*(w-j+1)*tres[-1]+(2*w-j+2)*tres[-2]
        assert num % j == 0
        tres.append(num//j)
    sal = []
    for p in (tres, [comb(w, k)*3**k for k in range(35)]):
        fallos = producto(base, p)
        sal.append(next(k for k in range(min(34, n)+1) if 2*fallos[k] <= comb(n, k)))
    return tuple(sal)


def clasificar(i, reloj, minimos, todo):
    m = len(reloj)
    verdad = sum(1 << x for x, d in enumerate(minimos) if d == 0)
    assert verdad
    opciones = [x for x, vale in enumerate(cuantificar(m, verdad)) if vale]
    fijas = min(x.bit_count() for x in opciones)
    plazo = min((i-reloj[(x & -x).bit_length()-1][0] for x in opciones if x.bit_count() <= 3),
                default=NUNCA)
    cambios, lectura = NUNCA, NUNCA
    p = None
    if fijas >= 3:
        b = fijas-2
        assert b == min(m-x.bit_length() for x, d in enumerate(minimos) if d == 0)
        prefijo = todo[:-b]
        bloques = Counter()
        j = 0
        while j < len(prefijo):
            k = j+1
            while k < len(prefijo) and prefijo[k][1]:
                k += 1
            bloques[k-j] += 1
            if k-j == 3:
                cambios = b+1
                lectura = i-prefijo[j][0]
            j = k
        assert max(bloques) <= 3
        p = medianas(bloques[1], bloques[2], bloques[3])
    return (fijas, cambios), (plazo, lectura), p


def verificar(series):
    cuentas = Counter()
    resumen = {s: {} for s in ('editar_uno', 'ventana_uno', 'mitad_uno')}
    candidatos, peso = [], 0
    for k in range(1, 8193):
        if 3**peso < 1 << k:
            peso += 1
        if k > 85 and 3 << k < 2*3**peso and 16*3**peso < 27 << k:
            candidatos.append((k, 32*3**peso < 51 << k))
    m = 0
    for i, base, reloj, minimos in recorrer(8192):
        if i < 123:
            continue
        while m < len(candidatos) and candidatos[m][0] < i:
            m += 1
        assert reloj == candidatos[m-len(reloj):m]
        coste, ventana, mediana = clasificar(i, reloj, minimos, candidatos[:m])
        resumen['editar_uno'][i] = coste
        if i >= 188:
            resumen['ventana_uno'][i] = ventana
        if mediana:
            resumen['mitad_uno'][i] = mediana
        if i in series['sitios_uno']:
            ultimas = {s: series[s][i] for s in ('sitios_uno', 'distancia_uno')}
            if i in series['patron_reserva']:
                ultimas['patron_reserva'] = series['patron_reserva'][i]
            assert por_palabra(reloj, minimos, ultimas, cuentas) == min(coste)
    for serie, datos in resumen.items():
        for limite, puntos in series[serie].items():
            for corte, punto in puntos.items():
                assert len(punto) == sum(i <= limite for i in datos)
                for i, codigo in punto.items():
                    f, c = datos[i]
                    assert i <= limite and codigo == (f <= corte)+2*(c <= corte)
                    cuentas[serie] += 1
    print('Votos cotejados', sorted(cuentas.items()), sum(cuentas.values()))
    assert sum(cuentas.values()) == 475188


def leer(base):
    salida = defaultdict(lambda: defaultdict(lambda: defaultdict(dict)))
    if base is None:
        for linea in (AQUI/'sitios_uno_20261214.jsonl').read_text(encoding='utf-8').splitlines():
            f = json.loads(linea)
            punto = salida[f['serie'][4:]][f['indice']][f['plazo']]
            for j, grupo in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
                punto.update(dict.fromkeys(f[grupo], j))
            assert len(punto) == f['total']
    else:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            for s in ('sitios_uno', 'distancia_uno', 'editar_uno', 'ventana_uno', 'mitad_uno', 'patron_reserva'):
                sql = '''SELECT indice,plazo,resto,formula,copa FROM fase3clases WHERE serie=?'''
                for i, t, x, f, c in db.execute(sql, ('abc_'+s,)):
                    salida[s][i][t][int(x)] = f+2*c
    return salida


def orbitas():
    from verificar_patron_uno import construir
    # 10 en cuatro pares disjuntos, 11 en la cola. Cambiar 96,104,169,180.
    construir(187, {85, 104, 115, 134, 153}, 4)
    todos = {85}
    bajos = set()
    p = 54
    for k in range(86, 4804):
        if 3**p < 1 << k:
            p += 1
        if 3 << k < 2*3**p and 16*3**p < 27 << k:
            todos.add(k)
            if 4461 < k < 4786 and 32*3**p < 51 << k:
                bajos.add(k)
    assert sorted(todos)[-2:] == [4786, 4797]
    assert min(bajos) == 4469
    a = todos-bajos
    orden = [k for k in sorted(todos) if 4453 < k < 4786]
    assert all(orden[j-1] in a for j in range(1, len(orden)) if orden[j] in bajos)
    # En el primer ejemplo 4461 es 1. El segundo tiene 0 central.
    construir(4804, a-{4453, 4786, 4797}, 4)
    construir(4804, (a | {4469})-{4461, 4786, 4797}, 4)


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--lote', action='store_true')
    lector.add_argument('--solo-orbitas', action='store_true')
    args = lector.parse_args()
    if args.solo_orbitas:
        orbitas()
    else:
        verificar(leer(None if args.lote else args.base))
