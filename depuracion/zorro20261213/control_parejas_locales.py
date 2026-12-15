"""Gatas y Ratón. Visitas y pares en todas las ventanas de un origen."""
from argparse import ArgumentParser
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_frecuencia_cuatro import CORTES, ESCALAS, capas, diagrama, firmas, calendarios

AQUI = Path(__file__).resolve().parent
PESOS = ((-5, 0), (-3, 0), (-2, 0), (-1, 0), (1, 0), (2, 0), (3, 0), (4, 0), (6, 0), (8, 0),
         (0, -8), (0, -4), (0, -2), (0, -1), (0, 1), (-4, 5), (-3, 4), (-2, 3), (-1, 2),
         (1, -8), (1, -4), (1, -3), (1, -2))
CORTES_G = (2100, 2120, 2121, 2122, 2123, 2124, 2159, 2160, 2200, 2220, 2221, 2250, 2300,
            2320, 2321, 2331, 2332, 2333, 2344, 2350, 2360, 2370, 2373, 2374)
MIL = (0, 1, 83, 84, 333, 334, 389, 390, 499, 500, 501, 630, 631, 632, 666, 667, 750, 900, 934)


def hacia_atras():
    # Tiempo 21-k. La fase se transporta hacia atrás desde la franja.
    a = 3**14*768
    b = 3**14*769
    c = (1 << 21)*768
    for _ in range(1053):
        a *= 2
        b *= 2
        sube = 1000000*b > 2999997*c
        if sube:
            c *= 3
        d = 999999*c
        assert d < 1000000*b <= 3*d and 18*a > 17*c
        alto = 2000000*b > 3*d
        doble = 6*a < 17*c
        yield (alto, doble, sube), alto and 16000000*b <= 27*d, alto and 16*a < 27*c


@lru_cache(None)
def grafo():
    n, arcos = diagrama(1)
    bajos = {k for k, (_, _, t) in enumerate(sorted(firmas('Una'))) if t in (20, 47)}
    return n, {f: tuple((k, hijos, k in bajos) for k, hijos in a) for f, a in arcos.items()}


def avance(filas, d, e, inverso):
    n, arcos = grafo()
    actual = {12: [1]*n}
    den = 0
    if inverso:
        yield n, den
    for f, segura, posible in filas:
        sig = {}
        total = 0
        escala = (max(0, -d)+max(0, -e))*segura
        visita = d*(posible if d > 0 else segura)
        par = bool(e) and (posible if e > 0 else segura)
        for distancia, valores in actual.items():
            normal = sig.setdefault(min(distancia+1, 12), [0]*n)
            cercano = sig.setdefault(1, [0]*n) if par else normal
            cambio = escala+visita+e*(par and distancia <= 11)
            for k, hijos, marcado in arcos[f]:
                if inverso:
                    x = sum(valores[u] for u in hijos)
                else:
                    x = valores[k]
                if not x:
                    continue
                if not inverso:
                    total += x
                if marcado:
                    if cambio:
                        x <<= cambio
                    destino = cercano
                else:
                    if escala:
                        x <<= escala
                    destino = normal
                if inverso:
                    destino[k] += x
                    total += x
                else:
                    for u in hijos:
                        destino[u] += x
        yield total, den+escala if inverso else den
        actual = {k: v for k, v in sig.items() if any(v)}
        den += escala


def costes(filas, d, e, inverso):
    # Huella de todos los numeradores enteros, con denominador potencia de dos.
    huella = hashlib.sha256()
    techos = []
    for n, den in avance(filas, d, e, inverso):
        b = n.bit_length()
        huella.update(den.to_bytes(4, 'big')+b.to_bytes(4, 'big'))
        huella.update(n.to_bytes((b+7)//8, 'big'))
        techos.append((n-1).bit_length()-den)
    return techos, huella.hexdigest()


def medida(peso):
    d, e = peso
    peaje = max(0, e)
    v, h = costes(tuple(capas()), d, e, False)
    w, j = costes(tuple(hacia_atras()), d, e, True)
    r = max(((v[c]+1+peaje)*10000+c-1)//c for c in CORTES)
    a = max(b-r*l//10000 for l, b in enumerate(v))
    b = max(c-r*l//10000 for l, c in enumerate(w))
    assert a+b+11+2*peaje <= 52 and abs(d)+abs(e) <= 9
    return d, e, r, a, b, a+b+11+peaje, *(r*c//10000-v[c]-peaje for c in CORTES), h, j


def bandas_antiguas(base, tasas):
    # La regla de partida se lee por voto y se vuelve a comprobar antes de ampliarla.
    sql = "SELECT resto,copa FROM fase3clases WHERE serie=? AND indice=? AND plazo=?"
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        for lado, nombre, m in ((-1, 'pocas', 150), (1, 'muchas', 1072)):
            pesos = [d for d, e in tasas if e == 0 and d*lado > 0]
            xs = list(range(m+1))
            for g in ESCALAS:
                datos = db.execute(sql, ('abc_'+nombre+'_cuatro', m, g))
                antes = {int(x): c for x, c in datos}
                assert sorted(antes) == xs
                ys = []
                for x in xs:
                    cero = g >= 2075 and x == 0 and lado < 0
                    vieja = cero or any(25*(10*x-lado)*d >= (250+lado)*(tasas[d, 0]+3-g)
                                        for d in pesos)
                    assert vieja == antes[x]
                    nueva = cero or any(d*x >= tasas[d, 0]+2-g for d in pesos)
                    assert not vieja or nueva
                    ys.append(antes[x]+2*nueva)
                yield punto('abc_solape_'+nombre, m, g, xs, ys)


def proyeccion(tasas, g, conjunta):
    # Condiciones estrictas sobre q=P/V. Se elimina v=10000V/D positivo.
    filas = [(d, e, r+2-g) for (d, e), r in tasas.items() if conjunta or d*e == 0]
    bajos = []
    altos = [F(1)]
    for d, e, h in filas:
        if h > 0:
            continue
        for x, y, j in [(0, 0, 1)]+filas:
            if j <= 0:
                continue
            b = j*e-h*y
            a = h*x-j*d
            if b > 0:
                altos.append(F(a, b))
            elif b < 0:
                bajos.append(F(a, b))
            else:
                assert a > 0
    l, u = max(bajos), min(altos)
    assert l < u and 0 < u <= 1
    return l, u


def razones(tasas):
    xs = list(range(1001))
    for g in CORTES_G:
        a, b = proyeccion(tasas, g, False)
        c, d = proyeccion(tasas, g, True)
        assert a <= c and d <= b
        print('Razón, g, límites separados y conjuntos', g, a, b, c, d)
        for nombre, lado, m, n in (('baja', -1, a, c), ('alta', 1, b, d)):
            ys = [int(lado*x >= 1000*lado*m)+2*(lado*x >= 1000*lado*n) for x in xs]
            yield punto('abc_razon_'+nombre, 1000, g, xs, ys)


def mascaras(base):
    for b, filas in calendarios(base):
        xs = list(range(len(filas)))
        m = max(map(len, filas))
        pares = []
        for dias in filas:
            v = len(dias)
            p = sum(y-x <= 11 for x, y in zip(dias, dias[1:]))
            minimo = max(0, 2*v-m-1)
            assert minimo <= p <= v-1
            pares.append((v, minimo, p))
        for k in MIL:
            ys = [int(1000*l >= k*v)+2*(1000*p >= k*v) for v, l, p in pares]
            yield punto('abc_razon_mascaras', b, k, xs, ys)


def ejecutar(base, procesos):
    if procesos > 1:
        from multiprocessing import Pool
        with Pool(procesos) as trabajos:
            medidas = trabajos.map(medida, PESOS)
    else:
        medidas = list(map(medida, PESOS))
    tasas = {}
    print('d e R A B K margen1 margen2 SHA256_directo SHA256_inverso')
    for fila in medidas:
        print(*fila)
        tasas[fila[:2]] = fila[2]
    puntos = [*bandas_antiguas(base, tasas), *razones(tasas), *mascaras(base)]
    for p in puntos:
        assert not p['formula']
        if p['plazo'] in (0, 389, 500, 631, 632, 2100, 2221, 2250, 2321, 2332, 2350, 2374):
            print('Serie, índice, corte, N, F, unión, quedan', p['serie'], p['indice'], p['plazo'],
                  p['total'], len(p['ambas']), p['total']-len(p['ninguna']), len(p['ninguna']))
    for s in sorted({p['serie'] for p in puntos}):
        grupo = [p for p in puntos if p['serie'] == s]
        print(s, len(grupo), sum(p['total'] for p in grupo))
    print('Puntos, votos', len(puntos), sum(p['total'] for p in puntos))
    return puntos


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    lector.add_argument('--procesos', type=int, default=1)
    args = lector.parse_args()
    filas = ejecutar(args.base, args.procesos)
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                               encoding='utf-8')
