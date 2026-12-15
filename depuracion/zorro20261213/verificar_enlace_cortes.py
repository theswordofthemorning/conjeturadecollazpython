"""Contraste del enlace por predecesores físicos y cocientes racionales."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sqlite3

from verificar_retorno_estrecho import diagrama, escalas

AQUI = Path(__file__).resolve().parent


def codificar(x):
    n = x.bit_length()
    return n.to_bytes(2, 'big')+x.to_bytes((n+7)//8, 'big')


def recuento(j):
    r = 23716 if j == 1 else 10473
    tipos, padres = diagrama('Una' if j == 1 else 'MarcaCuatro')
    n = len(tipos)
    vacio = [0]*n

    @lru_cache(None)
    def admite(alto, bajo):
        return [(i, [divmod(k, n) for k in padres[i]])
                for i in range(n) if (alto or tipos[i] < 2) and (bajo or tipos[i] % 2 == 0)]

    def propagar(filtros, semilla):
        antes = {}
        for k, opciones in enumerate(filtros):
            despues = {}
            for p, alto, bajo in opciones:
                actual = [0]*n
                if k == 0:
                    for i, _ in admite(alto, bajo):
                        actual[i] = semilla[(p-14)*n+i]
                else:
                    previo = antes.get(p, vacio), antes.get(p-1, vacio)
                    for i, arcos in admite(alto, bajo):
                        for a, u in arcos:
                            actual[i] += previo[a][u]
                despues[p] = actual
            yield despues
            antes = despues

    columnas = {}
    cargo = 0
    inicio = 0
    sumas = hashlib.sha256()
    for l, vectores in enumerate(propagar(escalas(22000, 126926), [1]*(2*n))):
        total = sum(map(sum, vectores.values()))
        sumas.update(codificar(total))
        if total > 1 << (r*l//100000+cargo):
            inicio = l
            while total > 1 << (r*l//100000+cargo):
                cargo += 1
        if l in (125743, 126797):
            a = 79335 if l == 125743 else 80000
            assert sorted(vectores) == [a+14, a+15]
            columnas[l] = vectores[a+14]+vectores[a+15]
    assert l == 126925
    huella = hashlib.sha256()
    maximos = {}
    filas = list(escalas(22000, 129))
    for c, columna in columnas.items():
        cocientes = []
        for k, (a, b) in enumerate(zip(propagar(filas, columna), propagar(filas, [1]*(2*n)))):
            p = filas[k][0][0]
            u = a[p]+a.get(p+1, vacio)
            v = b[p]+b.get(p+1, vacio)
            for x in u+v:
                huella.update(codificar(x))
            assert all(y or not x for x, y in zip(u, v))
            cocientes.append(max(F(x, y) for x, y in zip(u, v) if y))
        maximos[c] = cocientes
    evidencia = (AQUI/'evidencia_enlace_cortes.txt').read_text(encoding='utf-8')
    datos = ' '.join(map(str, (j, r, cargo, inicio, sumas.hexdigest(), huella.hexdigest())))
    assert 'Cálculo, J, tasa, cargo, lugar, sumas, enlaces '+datos in evidencia
    return list(zip(maximos[125743], maximos[126797]))


def comprobar(datos):
    @lru_cache(None)
    def razones(j, k, r):
        u, v = datos[j][k]
        return u/(1 << (r*125743//100000)), v/(1 << (r*126797//100000))

    for j, r, corte in ((1, 23716, 65), (4, 10473, 92)):
        assert next(k for k in range(129) if sum(razones(j, k, r)) <= 1) == corte
        assert all(sum(razones(j, k, r-1)) > 1 for k in range(129))
        a, b = razones(j, corte, r)
        p = F(2, 5) if j == 1 else F(1, 4)
        assert a <= p and b <= 1-p
    print('Dos sumas, dos perfiles y los dos primeros plazos comprobados.')
    return razones


def votos(razones, base):
    series = ('cifras', 'exponente', 'largo', 'razon', 'reparto', 'tasa')
    cantidades = Counter()
    vistos = set()

    def revisar(s, j, k, x, codigo):
        s = s.removeprefix('abc_').removesuffix('_enlace')
        assert s in series
        if s == 'reparto':
            a, b = razones(j, k, 23716 if j == 1 else 10473)
            p = F(x, 1000)
            f, c = max(a, b) <= min(p, 1-p), a <= p <= 1-b
        elif s == 'tasa':
            a, b = razones(j, k, x)
            f, c = max(a, b) <= F(1, 2), a+b <= 1
        elif s == 'cifras':
            r, bit = divmod(x, 2)
            error = F(3**14, 2**21)*(F(30000000, 29999999)*F(k+1, k)-1)
            limite = F(81, 2**j)
            f = 3*r*error < limite
            c = 3**bit*r*error < limite
        elif s == 'exponente':
            beta, objetivo = F(x, 1000), F(4300-k, 1000)
            f = max(F(190657, 59343), F(200, 21)*beta-1) >= objetivo
            c = max(F(76273, 23727), F(50000, 5243)*beta-1) >= objetivo
        elif s == 'largo':
            umbral = 65536 if j == 65536 else x*j//1000000
            resto, a = x-k, 1
            b = 16+23735*resto//100000
            for _ in range(7):
                if resto <= 126797:
                    break
                resto -= 126797
                a *= 3
                b -= 14
            f = umbral >= b and (1 << (umbral-b)) >= a*25782
            c = (x-k)*23716 < (umbral-31)*100000
        else:
            from verificar_parejas_locales import factible
            t = min(250, x) if j == 1 else max(250, x)
            ausente = not factible(k, t, True)
            f = ausente or k*250000 >= 59343*10000
            c = ausente or k*100000 >= 23727*10000
        assert f+2*c == codigo, (s, j, k, x, f, c, codigo)
        cantidades[s] += 1
        vistos.add((s, j, k))

    if base is None:
        for linea in (AQUI/'enlace_cortes_20261214.jsonl').read_text(encoding='utf-8').splitlines():
            p = json.loads(linea)
            for cod, categoria in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
                for x in p[categoria]:
                    revisar(p['serie'], p['indice'], p['plazo'], x, cod)
    else:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            sql = 'SELECT indice,plazo,resto,formula+2*copa FROM fase3clases WHERE serie=?'
            for s in series:
                for j, k, x, cod in db.execute(sql, ('abc_'+s+'_enlace',)):
                    revisar(s, j, k, int(x), cod)
    assert [cantidades[s] for s in series] == [36864, 23023, 89100, 10010, 46046, 7998]
    assert len(vistos) == 463
    print('Puntos y votos verificados', len(vistos), sum(cantidades.values()))


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--lote', action='store_true')
    lector.add_argument('--procesos', type=int, choices=(1, 2), default=1)
    args = lector.parse_args()
    if args.procesos == 2:
        from multiprocessing import Pool
        with Pool(2) as grupos:
            resultado = grupos.map(recuento, (1, 4))
    else:
        resultado = list(map(recuento, (1, 4)))
    votos(comprobar(dict(zip((1, 4), resultado))), None if args.lote else args.base)
