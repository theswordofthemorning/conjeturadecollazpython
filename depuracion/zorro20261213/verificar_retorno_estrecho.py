"""Contraste por convergentes y por predecesores de cada estado."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sqlite3

from verificar_cupo_resto import alternada, diagrama

AQUI = Path(__file__).resolve().parent
BITS = 65536


def convergentes():
    # A/B aproxima log(2)/log(3). Se usa el primer denominador mayor que 4q.
    unidad = 1 << (2*BITS+112)
    a, e = alternada(2, unidad)
    b, f = alternada(3, unidad)
    r, s = 2*a+b, a+b
    assert r > unidad and (3*e+2*f) << (2*BITS+64) < r
    p, q = 0, 1
    mayor = pasos = 0
    while q <= 4 << BITS:
        n, t = divmod(r, s)
        assert 0 < n < 1 << 20
        mayor = max(mayor, n)
        pasos += 1
        p, q = q, n*q+p
        r, s = s, t
    print('Cocientes, máximo y cifras finales', pasos, mayor, q.bit_length())


def saltos(mallas):
    # Verificar que los dos traslados cubren la franja y que ninguna
    # pareja con longitudes estrictamente menores la cubría.
    cociente = F(1)
    relativos = []
    for k in range(1, 25782):
        cociente /= 2
        if cociente < 1:
            cociente *= 3
        if not relativos:
            u, v = cociente, cociente/3
        elif cociente < u or cociente/3 > v:
            u, v = min(u, cociente), max(v, cociente/3)
        else:
            continue
        relativos.append((k, u/v))
    ratio = F(3**80000, 1 << 126797)/F(3**79335, 1 << 125743)
    assert ratio == F(3**665, 1 << 1054)
    return {m: next(k for k, x in relativos if x < F(m+1, m)) for m in mallas}


def escalas(m, hasta):
    # Se parte del peso mínimo que coloca 3^p sobre 2^(21+l).
    # Un peso menos puede servir por el ancho inicial. Se prueban
    # los tres pesos cercanos sin usar el índice del cálculo directo.
    den = 1 << 21
    pot = 3**14
    p = 14
    for _ in range(hasta):
        if pot < den:
            p += 1
            pot *= 3
        suelo = m*den*999999
        techo = 17*m*den
        lista = []
        for d, a in enumerate((pot//3, pot, pot*3), -1):
            x = (m+1)*a*1000000
            y = 2*m*a
            if x > suelo and y < techo:
                lista.append((p+d, 2*x > 3*suelo, 3*y < techo))
        assert 1 <= len(lista) <= 2
        yield tuple(lista)
        den *= 2


def totales(nombre, escala):
    tipo, padres = diagrama(nombre)
    n = len(tipo)
    vacio = [0]*n

    @lru_cache(None)
    def mascara(alto, bajo):
        return [(j, tuple(divmod(i, n) for i in padres[j]))
                for j in range(n) if (alto or tipo[j] < 2) and (bajo or not tipo[j] % 2)]

    anterior = {}
    for i, bandas in enumerate(escala):
        actual = {}
        for p, alto, bajo in bandas:
            t = vacio.copy()
            if i == 0:
                for j, _ in mascara(alto, bajo):
                    t[j] = 1
            else:
                fuentes = anterior.get(p, vacio), anterior.get(p-1, vacio)
                for j, entradas in mascara(alto, bajo):
                    for a, k in entradas:
                        t[j] += fuentes[a][k]
            actual[p] = t
        yield sum(sum(t) for t in actual.values())
        anterior = actual


def bloques():
    huellas = {}
    for linea in (AQUI/'evidencia_retorno_estrecho.txt').read_text(encoding='utf-8').splitlines():
        if linea.startswith('Huella '):
            _, j, m, n, suma = linea.split()
            huellas[int(j), int(m)] = int(n), suma
    assert len(huellas) == 26
    mallas = sorted({m for j, m in huellas})
    avances = saltos(mallas)
    votos = {}
    for m in mallas:
        hasta = 126798 if m == 22000 else 8192
        escala = list(escalas(m, hasta))
        for j, nombre, meta, r, d in ((1, 'Una', 2420, 23735, 16),
                                       (4, 'MarcaCuatro', 1100, 10485, 20)):
            huella = hashlib.sha256()
            for l, n in enumerate(totales(nombre, escala)):
                b = n.bit_length()
                huella.update(b.to_bytes(2, 'big')+n.to_bytes((b+7)//8, 'big'))
                if m == 22000:
                    cargo = -1 if l in (125743, 126797) else d
                    assert n < 1 << (l*r//100000+cargo)
                if 4096 <= l < 8192:
                    umbral = (1 << (l*meta//10000))-l-22
                    votos[meta, m, l] = int(n*126797 <= umbral)+2*int(n*avances[m] <= umbral)
            assert huellas[j, m] == (hasta, huella.hexdigest())
    print('Huellas comprobadas', len(huellas), 'total de cupos', sum(n for n, h in huellas.values()))
    return votos


def verificar(votos, base):
    cuenta = Counter()

    def cotejar(serie, indice, t, l, c):
        if serie.startswith('abc_malla_'):
            assert c == votos.pop((indice, t, l))
        elif serie == 'abc_alcance_retorno':
            assert c == int(F(9*l, 32) <= t)+2*int(F(23735*l, 100000) < t-31)
        elif serie == 'abc_brecha_retorno':
            meta = F(8500-t, 1000)
            h = F(l, 1000)
            anterior = max(F(32, 9), h*F(25, 4))-1
            nuevo = max(F(80, 19), h*F(200, 21))-1
            assert c == int(anterior >= meta)+2*int(nuevo >= meta)
        else:
            raise AssertionError(serie)
        cuenta[serie] += 1

    if base is None:
        lote = AQUI/'retorno_estrecho_20261214.jsonl'
        for linea in lote.read_text(encoding='utf-8').splitlines():
            f = json.loads(linea)
            for c, lista in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
                for l in f[lista]:
                    cotejar(f['serie'], f['indice'], f['plazo'], l, c)
    else:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            for s in ('malla_uno', 'malla_cuatro', 'alcance_retorno', 'brecha_retorno'):
                sql = '''SELECT indice,plazo,resto,formula,copa FROM fase3clases WHERE serie=?'''
                for indice, t, l, f, c in db.execute(sql, ('abc_'+s,)):
                    cotejar('abc_'+s, indice, t, int(l), f+2*c)
    assert not votos and len(cuenta) == 4 and sum(cuenta.values()) == 141212
    print('Votos verificados', sorted(cuenta.items()), sum(cuenta.values()))


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--lote', action='store_true')
    args = lector.parse_args()
    convergentes()
    verificar(bloques(), None if args.lote else args.base)
