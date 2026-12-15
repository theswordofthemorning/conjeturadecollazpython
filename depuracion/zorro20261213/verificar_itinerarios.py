"""Control por enumeración de itinerarios y suma independiente de sus pesos."""
from argparse import ArgumentParser
import base64
import zlib
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sqlite3

from verificar_enlace_cortes import codificar
from verificar_ventanas_interiores import calcular, diagrama, escalas, retroceso

AQUI = Path(__file__).resolve().parent


def superiores():
    den = 1 << 21
    a = 3**14
    p = 14
    for _ in range(125744):
        if a < den:
            p += 1
            a *= 3
        capa = []
        for k, m in enumerate((a//3, a, a*3), -1):
            alto = 22001*m*10**6
            bajo = 31001*m*2
            piso, techo = 22000*den*999999, 31000*den*17
            if alto > piso and bajo < techo:
                capa.append((p+k, 2*alto > 3*piso, 3*bajo < techo))
        assert 1 <= len(capa) <= 2
        yield tuple(capa)
        den *= 2


def otra(antes):
    tipos, padres = diagrama('Una')
    n = len(tipos)
    cero = [0]*n

    @lru_cache(None)
    def filtro(x, y):
        return [(i, [divmod(z, n) for z in padres[i]]) for i, t in enumerate(tipos)
                if (x or t < 2) and (y or not t % 2)]

    def propagar(capas, ini=None):
        previo = {}
        for indice, opciones in enumerate(capas):
            actual = {}
            for p, x, y in opciones:
                f = [0]*n
                if indice == 0:
                    for i, _ in filtro(x, y):
                        f[i] = 1 if ini is None else ini[(p-14)*n+i]
                else:
                    vec = previo.get(p, cero), previo.get(p-1, cero)
                    for i, rutas in filtro(x, y):
                        for b, u in rutas:
                            f[i] += vec[b][u]
                actual[p] = f
            yield actual
            previo = actual

    tramos = list(escalas(67000, 125744) if antes else superiores())
    entrada = list(escalas(22000, 129))
    assert tramos[:129] == entrada
    pre = list(propagar(retroceso(k) for k in range(-64, 1)))[-1]
    inicio = [int(bool(x)) for x in pre[14]+pre[15]]
    assert sum(inicio) == 87
    for salida in propagar(tramos, inicio):
        pass
    assert sorted(salida) == [79349, 79350]
    col = [x*b for x, b in zip(salida[79349]+salida[79350], inicio)]
    h = hashlib.sha256()
    cocientes = []
    for k, (u, v) in enumerate(zip(propagar(entrada, col), propagar(entrada, inicio))):
        p = min(u)
        a, b = u[p]+u.get(p+1, cero), v[p]+v.get(p+1, cero)
        for x in a+b:
            h.update(codificar(x))
        assert all(y or not x for x, y in zip(a, b))
        if k in (103, 128):
            cocientes.append(max(F(x, y) for x, y in zip(a, b) if y))
    return cocientes, h.hexdigest()


def anteriores():
    registro = []

    def guardar(l, n):
        registro.append(-(-(n << 32)//(1 << (l*23715//100000))))

    return registro, calcular(1, guardar)


def parte(i):
    if i == 0:
        return anteriores()
    return otra(i == 1)


def tabla_raices():
    from decimal import Decimal, localcontext
    with localcontext() as c:
        c.prec = 50
        for i in range(2500):
            n = int(Decimal(2)**(32+Decimal(i)/2500))
            assert n**2500 <= 1 << (80000+i) < (n+1)**2500
            yield n


def patrones(x, y, a, b):
    # Agrupar sólo por longitud consumida y último corte. Los únicos
    # criterios de parada son que el paso anterior cabía y ya no cabe otro.
    from itertools import product
    grupos = {}
    for n in range(1, 5):
        for palabra in product('CL', repeat=n):
            texto = ''.join(palabra)
            j = texto.count('L')
            largo = 125743*n+1054*j
            ultimo = 125743 if texto.endswith('C') else 126797
            escala = 164-32*(n+1)+29819*(n-j)+30069*j
            precios = grupos.setdefault((largo, ultimo, escala), [0]*4)
            costo = x**(n-j)*y**j
            precios[0] += costo
            if 'LL' not in texto:
                precios[1] += costo
            if j == 0:
                precios[2] += costo
                precios[3] += costo
            elif j == 1:
                precios[2] += costo
                lugar = texto.index('L')
                precios[3] += a**lugar*y*b**(n-1-lugar)
    return grupos


def contar(k, escalas, bases, precios, tabla):
    grupos = patrones(*precios)
    limites = 126797+k
    tramos = sorted({276206, 521810} | {x for t, ultimo, _ in grupos
                     for x in (t+limites-ultimo, t+limites) if 276206 < x < 521810})
    vivos = {(t, j): bytearray() for j in range(4) for t in range(5)}
    for inicio, fin in zip(tramos, tramos[1:]):
        hojas = [(t, e, p) for (t, ultimo, e), p in grupos.items() if t+limites-ultimo <= inicio < t+limites]
        assert hojas
        for l in range(inicio, fin):
            L = l+8
            exp = 23715*l//100000
            sumas = [[0]*4, [0]*4]
            for t, e, p in hojas:
                r = l-t
                desplazamiento = e+23715*r//100000-exp
                assert desplazamiento >= 0 and k <= r < limites
                for v, z in zip(sumas, (escalas[r], bases[r])):
                    coef = z << desplazamiento
                    for j, c in enumerate(p):
                        v[j] += c*coef
            inicial = int(exp+28 > max(65536, 2372*L//10000))
            h, v = divmod(2372*L, 10000)
            umbral = 1 << (164+max(65536, h)-exp)
            primero = 1 << (164+65536-exp) if exp <= 65536 else 0
            exacto = tabla[v//4] << (132+h-exp)
            g, u = divmod(2372*L+400, 10000)
            margen = tabla[u//4] << (132+g-exp)
            for j, (base, fino) in enumerate(zip(*sumas)):
                valor = 25781*fino+1
                vivos[0, j].append(inicial)
                vivos[1, j].append(int(25781*base+1 > umbral))
                vivos[2, j].append(int(valor > umbral))
                vivos[3, j].append(int(valor > max(primero, exacto)))
                vivos[4, j].append(int(valor > max(primero, margen)))
                if j == 3 and k == 128:
                    a, b = divmod(237227*L, 10**6)
                    assert valor <= tabla[b//400] << (132+a-exp)
                    if L == 280697:
                        a, b = divmod(237226*L, 10**6)
                        assert valor > (tabla[b//400+1]+1) << (132+a-exp)
    return vivos


def comprobar(datos, base):
    (finos, (_, cargos, filas, s, h)), (a, ant), (b, post) = datos
    prueba = (AQUI/'evidencia_itinerarios.txt').read_text()
    assert ' '.join((s, h, ant, post)) in prueba
    raices = list(tabla_raices())
    assert 67001*3**317340 > 67000*2**502972
    assert 31000*3**238670 > 31001*2**378283
    assert 3**318005 > 2**504026
    assert F(2304, 2049)**593 > 2**100
    casos = {}
    for i, k in enumerate((103, 128)):
        precios = []
        for u, e in ((filas[k][0], 29819), (filas[k][2], 30069), (a[i], 29819), (b[i], 29819)):
            n = u/(1 << (e-32))
            precios.append(-(-n.numerator//n.denominator))
        assert 'Factores '+' '.join(map(str, [k]+precios)) in prueba
        casos[k] = contar(k, [1 << (32+c) for c in cargos[1]], finos, precios, raices)
        for (t, j), v in casos[k].items():
            resumen = (k, t, j, v.count(1), v.index(1)+276214, v.rindex(1)+276214)
            assert 'Abiertos '+' '.join(map(str, resumen))+'\n' in prueba
    assert (casos[128][4, 3].count(1), casos[128][4, 3].index(1), casos[128][4, 3].rindex(1)) == (
        98686, 276272-276214, 389113-276214)
    longitudes = {}
    for linea in (AQUI/'longitudes_itinerarios_20261214.jsonl').read_text().splitlines():
        p = json.loads(linea)
        s, k, t = p['serie'], p['indice'], p['plazo']
        assert p['primero'] == 276214 and p['total'] == 476131 and p['fecha'] == '2026-12-14'
        assert (s, k, t) not in longitudes and 0 <= t <= 4
        if s == 'abc_pasos_itinerario':
            assert k == 2372
            u, v = casos[103][t, 3], casos[128][t, 3]
        else:
            j = {'abc_cola_itinerario': 0, 'abc_fase_itinerario': 2}[s]
            u, v = casos[k][t, j], casos[k][t, j+1]
        datos = zlib.decompress(base64.b64decode(p['datos'], validate=True))
        assert hashlib.sha256(datos).hexdigest() == p['sha256'] and len(datos) == 476131
        assert datos[:len(u)] == bytes((not x)+2*(not y) for x, y in zip(u, v))
        assert datos[len(u):].count(3) == 752344-521817
        longitudes[s, k, t] = datos
    assert len(longitudes) == 25
    codigos = longitudes['abc_pasos_itinerario', 2372, 1]
    assert [l for l, u in enumerate(codigos, 276214) if u == 1] == [378394,378398,378407,378408,378411,378415]
    restos = {}
    for linea in (AQUI/'restos_itinerarios_20261214.jsonl').read_text().splitlines():
        p = json.loads(linea)
        k, t = p['indice'], p['plazo']
        assert (k, t) not in restos and p['serie'] == 'abc_resto_itinerario'
        assert p['fecha'] == '2026-12-14' and p['total'] == 2500
        v = [None]*2500
        for i, grupo in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
            for r in p[grupo]:
                assert 0 <= r < 2500 and v[r] is None
                l = t+(r-t) % 2500
                a, b = (not any(casos[k][j, 3][l-276214::2500]) for j in (0, 4))
                assert i == a+2*b
                v[r] = i
        assert None not in v
        restos[k, t] = v
    assert len(restos) == 40
    if base:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            for (s, k, t), valores in longitudes.items():
                consulta = """SELECT primero,codigos FROM fase3longitudes
                          WHERE serie=? AND indice=? AND plazo=? ORDER BY primero"""
                pos = 276214
                for primero, texto in db.execute(consulta, (s, k, t)):
                    assert pos == primero
                    assert bytes(map(int, texto)) == valores[pos-276214:pos-276214+len(texto)]
                    pos += len(texto)
                assert pos == 752345
            n = 0
            for k, t, x, u in db.execute("""SELECT indice,plazo,resto,formula+2*copa
                                           FROM fase3clases WHERE serie='abc_resto_itinerario'"""):
                assert restos[k, t][int(x)] == u
                n += 1
            assert n == 100000
    print('Cuatro huellas, 11903275 votos de longitud y 100000 de resto verificados.',
          'Base y lotes.' if base else 'Lotes.')


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--lote', action='store_true')
    lector.add_argument('--procesos', type=int, choices=(1, 2, 3), default=1)
    args = lector.parse_args()
    if args.procesos > 1:
        from multiprocessing import Pool
        with Pool(args.procesos) as grupo:
            valores = grupo.map(parte, range(3))
    else:
        valores = list(map(parte, range(3)))
    comprobar(valores, None if args.lote else args.base)
