"""Segundo control. Predecesores físicos, umbrales racionales y tramos deslizantes."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from math import comb
from pathlib import Path
import re
import sqlite3

from verificar_cupo_resto import diagrama

AQUI = Path(__file__).resolve().parent
TASAS = {None: 2072, -5: 2082, -3: 2112, -2: 2153, -1: 2232, 0: 2385,
         1: 2666, 2: 3131, 3: 3801, 4: 4638, 6: 6575, 8: 8648}


def escalas():
    den = 1 << 21
    pot = 3**14
    p = 14
    for _ in range(25782):
        if pot < den:
            p += 1
            pot *= 3
        opciones = []
        for i, valor in enumerate((pot//3, pot, pot*3), p-1):
            # Intervalo [lo,hi) para W, en unidades de 1/base.
            lo, hi, base = 768*valor, 769*valor, den*768
            supera = hi*1000000 > base*999999
            if not supera or 2*lo >= 17*base:
                continue
            par = hi*2000000 > 2999997*base
            seguro = par and hi*16000000 <= 26999973*base
            cabe = par and 16*lo < 27*base
            opciones.append((i, par, 6*lo < 17*base, seguro, cabe))
        assert 1 <= len(opciones) <= 2
        yield opciones
        den *= 2


def sumas(d, filtros, tipo, padres, cuatro):
    n = len(tipo)

    @lru_cache(None)
    def admite(par, bajo):
        return tuple((j, tuple(divmod(v, n) for v in padres[j]))
                     for j in range(n) if (par or tipo[j] < 2) and (bajo or tipo[j] % 2 == 0))

    anterior = {}
    vacio = [0]*n
    den = 0
    for l, fila in enumerate(filtros):
        total = 0
        actual = {}
        paso = max(0, -(d or 0)) if any(x[3] for x in fila) else 0
        for p, par, bajo, segura, cabe in fila:
            hijos = vacio.copy()
            origen = anterior.get(p, vacio), anterior.get(p-1, vacio)
            for j, entradas in admite(par, bajo):
                v = 1 if l == 0 else 0
                for a, k in entradas:
                    v += origen[a][k]
                total += v
                candidato = cuatro[j]
                if d is None and candidato and segura:
                    continue
                extra = 0
                if d and candidato and (segura if d < 0 else cabe):
                    extra = d
                hijos[j] = v << (paso+extra)
            actual[p] = hijos
        yield total, den
        anterior = actual
        den += paso


def contraste():
    for u, v, a, b in ((485, 1054, 306, 665), (24727, 25781, 15601, 16266)):
        menor, mayor = F(3**a, 1 << u), F(3**b, 1 << v)
        assert menor < 1 < mayor and mayor/menor < F(769, 768)
    tipo, padres = diagrama('Una')
    filas = (AQUI/'UnaDatos.lean').read_text(encoding='utf-8').splitlines()
    ternas = sorted({tuple(map(int, re.findall('[0-9]+', l)[:3])) for l in filas
                      if l.lstrip().startswith('⟨')})
    cuatro = [t in (20, 47) for z, c, t in ternas]
    evidencia = (AQUI/'evidencia_frecuencia_cuatro.txt').read_text(encoding='utf-8')
    huellas = {l.split()[1]: l.split()[2] for l in evidencia.splitlines() if l.startswith('Huella ')}
    filtros = list(escalas())
    pesos = {}
    for d, r in TASAS.items():
        huella = hashlib.sha256()
        cortes = []
        for l, (total, den) in enumerate(sumas(d, filtros, tipo, padres, cuatro)):
            b = total.bit_length()
            huella.update(den.to_bytes(2, 'big')+b.to_bytes(2, 'big')+total.to_bytes((b+7)//8, 'big'))
            assert total <= 1 << (den+r*l//10000+20)
            if l in (24727, 25781):
                assert 2*total <= 1 << (den+r*l//10000)
                cortes.append(2*total > 1 << (den+(r-1)*l//10000))
            if l in (512, 4096, 8192, 24727, 25781):
                pesos[l, d] = total, den
        assert any(cortes)
        assert huella.hexdigest() == huellas[str(d)]
    print('Huellas y sumas exactas', len(huellas), len(filtros)*len(TASAS))
    return pesos


def prefijos():
    reloj = []
    p = 0
    for k in range(219):
        while 3**p <= 1 << k:
            p += 1
        if k >= 85 and F(3, 2) < F(3**p, 1 << k) < F(27, 16):
            reloj.append(k)
    listas = {}
    for b in (134, 180, 218):
        r = reloj.index(b)
        for x in range(1 << (r-1)):
            dias = {85, b}
            dias.update(t for j, t in enumerate(reloj[1:r]) if x & (1 << j))
            suma = [0]
            for t in range(85, b+1):
                suma.append(suma[-1]+int(t in dias))
            listas[b, x] = suma
        malos = sum(all(16*(s[j+32]-s[j]) < 32 for j in range(len(s)-32))
                    for (k, _), s in listas.items() if k == b)
        assert malos == sum(comb(r-3*a-1, a-1) for a in range(1, r//4+1))
        print('Última, saltos, sin par en 32', b, r, malos)
    return listas

def votos(ruta, pesos):
    listas = prefijos()
    cuenta = Counter()

    @lru_cache(None)
    def limites(g, lado, ampliada):
        if lado == 1:
            return min(F(251, 250)*F(t+3-g, 10000*d)+F(1, 100000)
                       for d, t in TASAS.items() if d and d > 0 and (d == 1 or ampliada))
        minimo = max(F(249, 250)*F(g-3-t, -10000*d)-F(1, 100000)
                     for d, t in TASAS.items() if d and d < 0 and (d == -1 or ampliada))
        return max(F(0), minimo) if ampliada and g >= 2075 else minimo

    def comprobar(serie, h, g, x, cod):
        if serie == 'abc_tramo_cuatro':
            t = h-84-g
            s = listas[h, x]
            f = 16*s[t] >= t
            c = 16*max(s[k+t]-s[k] for k in range(g+1)) >= t
        elif serie == 'abc_ventana_cuatro':
            def sirve(d):
                n, den = pesos[h, d]
                potencia = den+g*h//10000+(d or 0)*x
                return potencia >= 0 and n <= 1 << potencia
            f = sirve(-1) or sirve(1)
            c = any(sirve(d) for d in TASAS if d) or x == 0 and sirve(None)
        else:
            assert serie in ('abc_pocas_cuatro', 'abc_muchas_cuatro')
            lado = 1 if serie == 'abc_muchas_cuatro' else -1
            def cubre(ampliada):
                return lado*(F(x, 10000)-limites(g, lado, ampliada)) >= 0
            f, c = cubre(False), cubre(True)
        assert f+2*c == cod, (serie, h, g, x, cod, f, c)
        cuenta[serie] += 1

    if ruta is None:
        fichero = AQUI/'frecuencia_cuatro_20261214.jsonl'
        for linea in fichero.read_text(encoding='utf-8').splitlines():
            r = json.loads(linea)
            for cod, grupo in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
                for x in r[grupo]:
                    comprobar(r['serie'], r['indice'], r['plazo'], x, cod)
    else:
        with sqlite3.connect(ruta.resolve().as_uri()+'?mode=ro', uri=True) as db:
            for s in ('tramo', 'ventana', 'pocas', 'muchas'):
                serie = 'abc_'+s+'_cuatro'
                sql = 'SELECT indice,plazo,resto,formula+2*copa FROM fase3clases WHERE serie=?'
                for h, g, x, c in db.execute(sql, (serie,)):
                    comprobar(serie, h, g, int(x), c)
    print('Votos contrastados', sorted(cuenta.items()), sum(cuenta.values()))
    assert sorted(cuenta.values()) == [3473, 24679, 136272, 157826]


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--lote', action='store_true')
    args = lector.parse_args()
    votos(None if args.lote else args.base, contraste())
