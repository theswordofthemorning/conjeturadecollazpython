"""Contraste por sitios enteros, fecha de última marca y proyecciones racionales."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import sqlite3

from verificar_frecuencia_cuatro import diagrama, escalas

AQUI = Path(__file__).resolve().parent
TASAS = {(-5, 0): 2082, (-3, 0): 2112, (-2, 0): 2153, (-1, 0): 2232,
         (1, 0): 2666, (2, 0): 3131, (3, 0): 3801, (4, 0): 4638,
         (6, 0): 6575, (8, 0): 8648, (0, -8): 2330, (0, -4): 2332,
         (0, -2): 2342, (0, -1): 2355, (0, 1): 2465, (-4, 5): 2122,
         (-3, 4): 2157, (-2, 3): 2219, (-1, 2): 2319, (1, -8): 2508,
         (1, -4): 2516, (1, -3): 2524, (1, -2): 2541}


def anteriores():
    p = 14
    for k in range(1, 1054):
        base = (3**14 << k)
        den = (1 << 21)*3**(14-p)
        if base >= 3*den:
            p -= 1
            den *= 3
        assert den <= base < 3*den
        fila = []
        for i in (p-1, p, p+1):
            a = F(base, den)*F(3)**(i-p)
            b = a*F(769, 768)
            if b <= F(999999, 1000000) or a >= F(17, 2):
                continue
            alto = b > F(2999997, 2000000)
            fila.append((i, alto, a < F(17, 6), alto and 16*b <= F(26999973, 1000000),
                         alto and 16*a < 27))
        yield fila


@lru_cache(None)
def tablas():
    tipo, padres = diagrama('Una')
    filas = (AQUI/'UnaDatos.lean').read_text(encoding='utf-8').splitlines()
    ternas = sorted({tuple(map(int, re.findall('[0-9]+', l)[:3])) for l in filas
                      if l.lstrip().startswith('⟨')})
    hijos = [[] for _ in tipo]
    for i in range(len(tipo)):
        for clave in padres[i]:
            a, j = divmod(clave, len(tipo))
            hijos[j].append((a, i))
    return tipo, padres, hijos, [t in (20, 47) for z, c, t in ternas]


@lru_cache(None)
def conexiones(inverso, alto, bajo):
    tipo, padres, hijos, cuatro = tablas()
    return [(i, cuatro[i], hijos[i] if inverso else [divmod(j, len(tipo)) for j in padres[i]])
            for i in range(len(tipo)) if (alto or tipo[i] < 2) and (bajo or tipo[i] % 2 == 0)]


@lru_cache(None)
def etapas(inverso):
    return list(anteriores() if inverso else escalas())


def totales(d, e, inverso):
    # La clave guarda el exponente absoluto y la fecha de la última marca.
    # La fecha -1 equivale a no haber encontrado otra marca en las once anteriores.
    vacia = [0]*190
    anterior = {(i, -1): [1]*190 for i in (14, 15)} if inverso else {}
    den = 0
    if inverso:
        yield 380, 0
    for k, fila in enumerate(etapas(inverso)):
        actual = {}
        total = 0
        compensar = (max(0, -d)+max(0, -e)) if any(t[3] for t in fila) else 0
        for p, alto, bajo, segura, posible in fila:
            marca = segura if d < 0 else posible
            pareja = e and (segura if e < 0 else posible)
            fechas = {j for _, j in anterior} or {-1}
            for j in fechas:
                origen = anterior.get((p, j), vacia), anterior.get((p+1 if inverso else p-1, j), vacia)
                normal = actual.setdefault((p, j if k-j < 11 else -1), vacia.copy())
                reciente = actual.setdefault((p, k), vacia.copy()) if pareja else normal
                for i, cuenta, lista in conexiones(inverso, alto, bajo):
                    v = int(not inverso and k == 0)
                    for a, u in lista:
                        v += origen[a][u]
                    if not v:
                        continue
                    if not inverso:
                        total += v
                    factor = compensar
                    if cuenta:
                        factor += d*marca
                        if pareja and j >= 0:
                            assert k-j <= 11
                            factor += e
                    v <<= factor
                    if inverso:
                        total += v
                    (reciente if cuenta else normal)[i] += v
        den += compensar
        yield total, den if inverso else den-compensar
        anterior = {z: v for z, v in actual.items() if any(v)}


def comprueba(peso):
    d, e = peso
    r = TASAS[peso]
    margenes = []
    cargos = []
    firmas = []
    for inverso in (False, True):
        huella = hashlib.sha256()
        cargo = 0
        for l, (n, den) in enumerate(totales(d, e, inverso)):
            b = n.bit_length()
            huella.update(den.to_bytes(4, 'big')+b.to_bytes(4, 'big')+n.to_bytes((b+7)//8, 'big'))
            while n > (1 << (den+r*l//10000+cargo)):
                cargo += 1
            if l in (24727, 25781):
                m = 0
                while n << (1+m+max(0, e)) <= 1 << (den+r*l//10000):
                    m += 1
                assert m >= 1
                margenes.append(m)
        assert l == (1053 if inverso else 25781)
        cargos.append(cargo)
        firmas.append(huella.hexdigest())
    assert any((r-1)*l//10000+m <= r*l//10000 for l, m in zip((24727, 25781), margenes))
    k = sum(cargos)+11+max(0, e)
    assert k+max(0, e) <= 52 and max(abs(d), abs(e)) <= 8
    return d, e, r, *cargos, k, *margenes, *firmas


def contraste(procesos):
    lineas = (AQUI/'evidencia_parejas_locales.txt').read_text(encoding='utf-8').splitlines()
    if procesos > 1:
        from multiprocessing import Pool
        with Pool(procesos) as trabajos:
            filas = trabajos.map(comprueba, TASAS)
    else:
        filas = list(map(comprueba, TASAS))
    assert lineas[1:1+len(filas)] == [' '.join(map(str, r)) for r in filas]
    print('Huellas y sumas', 2*len(filas), (25782+1054)*len(filas))


@lru_cache(None)
def factible(g, t, conjunta):
    # Intersección directa con p=t*v/1000. Para cada v se exige 0<=p<v.
    if t == 1000:
        return False
    lo, hi = F(0), F(10000)
    for (d, e), r in TASAS.items():
        if not conjunta and d*e:
            continue
        a = 1000*d+t*e
        b = 1000*(r+2-g)
        if a < 0:
            lo = max(lo, F(b, a))
        elif a > 0:
            hi = min(hi, F(b, a))
        elif b <= 0:
            return False
    return lo < hi


@lru_cache(None)
def limites(g, lado):
    techos, nuevos = [], []
    for (d, e), r in TASAS.items():
        if e == 0 and lado*d > 0:
            techos.append(F(250+lado, 250)*F(r+3-g, abs(d))+F(1, 10))
            nuevos.append(F(r+2-g, abs(d)))
    if lado < 0 and g >= 2075:
        techos.append(F(0))
        nuevos.append(F(0))
    return min(techos), min(nuevos)


@lru_cache(None)
def catalogo(b):
    m = {134: 6, 180: 11, 218: 15}[b]
    registros = []
    cotas = {}
    for x in range(1 << (m-2)):
        codigo = 1+2*x+(1 << (m-1))
        v = codigo.bit_count()
        p = (codigo & (codigo >> 1)).bit_count()
        cotas[v] = min(p, cotas.get(v, m))
        registros.append((v, p))
    return [(F(cotas[v], v), F(p, v)) for v, p in registros]


def votos(base):
    series = ['abc_'+s for s in ('solape_pocas', 'solape_muchas', 'razon_alta',
                                 'razon_baja', 'razon_mascaras')]
    vistos = Counter()
    totales = Counter()

    def caso(serie, h, g, x, cod):
        if serie == 'abc_razon_mascaras':
            u, v = catalogo(h)[x]
            f, c = u >= F(g, 1000), v >= F(g, 1000)
        elif serie in ('abc_razon_alta', 'abc_razon_baja'):
            # La pendiente 1/4 es interior para todas las escalas de la serie.
            # Por convexidad basta estudiar el borde pedido más próximo a ella.
            assert h == 1000 and factible(g, 250, True)
            t = max(250, x) if serie == 'abc_razon_alta' else min(250, x)
            f, c = not factible(g, t, False), not factible(g, t, True)
        else:
            lado = 1 if serie == 'abc_solape_muchas' else -1
            a, b = limites(g, lado)
            f, c = lado*x >= a, lado*x >= b
        assert f+2*c == cod, (serie, h, g, x, cod, f, c)
        vistos[serie, h, g] += 1
        totales[serie] += 1

    if base is None:
        for linea in (AQUI/'parejas_locales_20261214.jsonl').read_text(encoding='utf-8').splitlines():
            r = json.loads(linea)
            for cod, grupo in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
                for x in r[grupo]:
                    caso(r['serie'], r['indice'], r['plazo'], x, cod)
    else:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            sql = 'SELECT indice,plazo,resto,formula+2*copa FROM fase3clases WHERE serie=?'
            for serie in series:
                for h, g, x, c in db.execute(sql, (serie,)):
                    caso(serie, h, g, int(x), c)
    assert len(vistos) == 151 and [totales[s] for s in series] == [3473, 24679, 24024, 24024, 165680]
    print('Puntos y votos verificados', len(vistos), sum(totales.values()))


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--lote', action='store_true')
    lector.add_argument('--procesos', type=int, default=1)
    lector.add_argument('--solo-votos', action='store_true')
    args = lector.parse_args()
    if not args.solo_votos:
        contraste(args.procesos)
    votos(None if args.lote else args.base)
