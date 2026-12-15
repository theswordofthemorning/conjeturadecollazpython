"""Contraste por pesos absolutos y diferencia de caminos en una frontera."""
from argparse import ArgumentParser
from array import array
import base64
from fractions import Fraction as F
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sqlite3
import zlib

from verificar_ventanas_interiores import diagrama, retroceso
from verificar_itinerarios import tabla_raices

AQUI = Path(__file__).resolve().parent


def calcular_capas():
    # El exponente p sitúa la pendiente central entre uno y tres.
    # Para los pesos vecinos se comprueban las dos alturas y los dos
    # pisos. Cada máscara tiene cuatro clases por exponente.
    escala = 1 << 144
    a = b = 3**14 << 123
    p = 14
    ultimo = 14
    datos = []
    fronteras = {}
    for l in range(390224):
        if a < escala:
            assert b < escala
            p += 1
            a *= 3
            b *= 3
        assert a >= escala and b < 3*escala
        pesos = []
        for e in (-1, 0, 1):
            u = a*3**(1+e)
            v = b*3**(1+e)
            w = 3*escala
            if v*22001*10**6 < w*22000*999999 or 2*u > 17*w:
                continue
            assert u*22001*10**6 > w*22000*999999 and 2*v < 17*w
            pesos.append((p+e, u, v))
        base = pesos[0][0]
        assert base-ultimo in (0, 1) and len(pesos) in (1, 2)
        fijos = globales = 0
        for t, u, v in pesos:
            for tipo in range(4):
                bit = 1 << (4*(t-base)+tipo)
                n, d = (2999997, 2000000) if tipo >= 2 else (999999, 1000000)
                m = 6 if tipo % 2 else 2
                if v*22001*d < n*w*22000 or m*u > 17*w:
                    continue
                assert u*22001*d > n*w*22000 and m*v < 17*w
                globales |= bit
                if u*d > n*w:
                    fijos |= bit
                else:
                    assert v*d < n*w
                    y = F(n << (l+21), d*3**t)
                    grupo = fronteras.setdefault(y, {})
                    grupo[l] = grupo.get(l, 0) | bit
                if m*u*22001 > 17*w*22000:
                    y = F(17 << (l+21), m*3**t)
                    grupo = fronteras.setdefault(y, {})
                    grupo[l] = grupo.get(l, 0) | bit
                else:
                    assert m*v*22001 < 17*w*22000
        datos.append((base-ultimo, fijos, globales))
        ultimo = base
        a //= 2
        b = (b+1)//2
    eventos = []
    for y, g in sorted(fronteras.items()):
        assert 1 < y < F(22001, 22000)
        sube = all(not datos[l][1] & mascara for l, mascara in g.items())
        assert sube or all((datos[l][1] & mascara) == mascara for l, mascara in g.items())
        eventos.append((y, sube, sorted(g.items())))
    assert all((not sube and len(f) == 1) or
               (sube and len(f) == 2 and f[0][0]+1 == f[1][0]) for _, sube, f in eventos)
    assert len(eventos) == 31 and sum(sube for _, sube, _ in eventos) == 15
    return datos, eventos


def armar():
    tipos, padres = diagrama('Una')
    n = len(tipos)
    anteriores = {}
    for j in range(-64, 1):
        actual = {}
        for p, abajo, arriba in retroceso(j):
            pre = anteriores.get(p, set()), anteriores.get(p-1, set())
            actual[p] = {i for i, t in enumerate(tipos)
                         if (abajo or t < 2) and (arriba or not t % 2)
                         and (j == -64 or any(k % n in pre[k//n] for k in padres[i]))}
        anteriores = actual
    inicial = [int(i in anteriores[p]) for p in (14, 15) for i in range(n)]
    assert sum(inicial) == 87
    filas, eventos = calcular_capas()
    cambios = {}
    for y, sube, pares in eventos:
        for l, m in pares:
            assert l not in cambios
            cambios[l] = m
    llaves = [(a, f) for a, _, f in filas]
    red = {}
    for salto, mascara in set(llaves) | {(filas[l][0], filas[l][2] ^ m) for l, m in cambios.items()}:
        opciones = []
        for i in range(2*n):
            b, t = divmod(i, n)
            if mascara & (1 << (b*4+tipos[t])):
                arcos = []
                for j in padres[t]:
                    a, u = divmod(j, n)
                    e = b+salto-a
                    if e in (0, 1):
                        arcos.append(e*n+u)
                if arcos:
                    opciones.append((i, arcos))
        red[salto, mascara] = opciones

    @lru_cache(None)
    def prolongar(pasos):
        buenos = None
        for f in reversed(pasos):
            buenos = {u for i, arcos in red[f] if buenos is None or i in buenos for u in arcos}
        return tuple(buenos)

    futuros = [prolongar(tuple(llaves[l+1:l+65])) if l <= 126925 or l >= 276206 else ()
               for l in range(390160)]
    return inicial, eventos, llaves, red, futuros


def iniciar(datos):
    global CONTEXTO
    CONTEXTO = datos


def calcular(clave):
    inicial, eventos, llaves, red, futuros = CONTEXTO
    escala = 96
    n = len(inicial)
    limites = {'ancha': (1, F(22001, 22000), 126925), 'tres': (F(92001, 92000), F(22001, 22000), 125743),
               'alta': (F(27601, 27600), F(22001, 22000), 126925), 'anterior': (1, F(67001, 67000), 125743),
               'posterior': (F(31001, 31000), F(22001, 22000), 125743), 'larga': (1, F(270001, 270000), 126797)}
    interseccion = {}
    if clave in limites:
        minimo, maximo, largo = limites[clave]
    else:
        minimo = maximo = 1 if clave == -1 else eventos[clave][0]
        largo = 390159
        if clave != -1:
            for l, m in eventos[clave][2]:
                s, z = llaves[l]
                interseccion[l] = red[s, z ^ m]
    primer = min(interseccion, default=-2)
    ultimo = max(interseccion, default=-2)
    reemplazos = {}
    for y, sube, cambios in eventos:
        if (sube and y > maximo) or (not sube and y <= minimo):
            for l, m in cambios:
                s, z = llaves[l]
                reemplazos[l] = red[s, z ^ m]

    def paso(v, opciones):
        w = [0]*n
        for i, vecinos in opciones:
            t = 0
            for u in vecinos:
                t += v[u]
            w[i] = t
        return w

    def factores(v, s):
        u = inicial[:]
        w = [x*y for x, y in zip(inicial, v)]
        res = []
        for j in range(1, 129):
            u, w = paso(u, red[llaves[j]]), paso(w, red[llaves[j]])
            if j in (103, 128):
                x = max(F(a, b) for a, b in zip(w, u) if b)
                assert all(b or not a for a, b in zip(w, u))
                x /= 1 << (s-32)
                res.append(-(-x.numerator//x.denominator))
        return res

    v = [x << escala for x in inicial]
    cifras = array('Q')
    cargo = 0
    precios = []
    for l in range(largo+1):
        if l:
            if l in interseccion:
                # Los caminos que se admitían también al otro lado de
                # la frontera se descuentan al terminar las capas comunes.
                solapan = paso(v if l == primer else solapan, interseccion[l])
            v = paso(v, reemplazos.get(l, red[llaves[l]]))
            if l == ultimo:
                v = [x-y for x, y in zip(v, solapan)]
                assert min(v) >= 0
            if l % 257 == 0 and l != primer:
                bits = 23715*l//100000-cargo
                cargo += bits
                v = [-(-x >> bits) if x else 0 for x in v]
        desplazamiento = escala+23715*l//100000-cargo
        if l <= 126925 or l >= 276206:
            total = sum(v[i] for i in futuros[l]) if l >= primer else 0
            if primer <= l < ultimo:
                total -= sum(solapan[i] for i in futuros[l])
            cifras.append(-(-total >> (desplazamiento-32)))
        if clave in limites and clave != 'alta' and l == (126797 if clave == 'larga' else 125743):
            precios = factores(v, desplazamiento)
    return cifras, precios


def generar(procesos):
    datos = armar()
    claves = [-1]+[i for i, (_, sube, _) in enumerate(datos[1]) if sube]
    claves.extend(['ancha', 'tres', 'alta', 'anterior', 'posterior', 'larga'])
    if procesos > 1:
        from multiprocessing import Pool
        with Pool(procesos, initializer=iniciar, initargs=(datos,)) as grupo:
            filas = grupo.map(calcular, claves, chunksize=1)
    else:
        iniciar(datos)
        filas = list(map(calcular, claves))
    return datos[1], dict(zip(claves, filas))



def revisar(datos, k, raices):
    # Sumar las contribuciones de cada lista completa en los intervalos
    # en que esa lista es posible. El último corte delimita el intervalo.
    from itertools import product
    c, d = 125743, 126797
    base, alta = datos['ancha'][0], datos['alta'][0]
    n = 390167-276214+1
    totales = [[0]*n for _ in range(4)]
    completa = [0]*n
    cola = [0]*126926
    for a, (valores, _) in datos.items():
        if isinstance(a, int):
            for i in range(n):
                completa[i] += valores[126926+i]
            for i in range(len(cola)):
                cola[i] += valores[i]

    def escala(j):
        return 4743*j//20000

    def costo(clave):
        return datos[clave][1][int(k == 128)]

    for m in (2, 3):
        for pasos in product((c, d), repeat=m):
            if pasos.count(d) > 1:
                continue
            total = sum(pasos)
            inicio = max(276206, total-pasos[-1]+d+k)
            ultimo = min(390159, total+d+k-1)
            precio = 1
            for i, paso in enumerate(pasos):
                if d not in pasos:
                    precio *= costo('ancha')
                elif paso == d:
                    precio *= costo('larga')
                else:
                    precio *= costo('anterior' if i < pasos.index(d) else 'posterior')
            nuevo = precio if pasos != (c, c, c) else costo('tres')*costo('ancha')**2
            bits = 164-32*(m+1)+sum(map(escala, pasos))
            for l in range(inicio, ultimo+1):
                t = l-total
                i = l-276206
                mult = 1 << (bits+escala(t)-escala(l))
                totales[0][i] += precio*mult*base[t]
                totales[1][i] += nuevo*mult*base[t]
                totales[2][i] += nuevo*mult*(alta if d in pasos else base)[t]
                totales[3][i] += nuevo*mult*(alta if d in pasos else cola)[t]
    totales.append([v*2**132 for v in completa])
    resultado = {}
    for j, cuentas in enumerate(totales):
        sin, con = bytearray(), bytearray()
        for L, v in enumerate(cuentas, 276214):
            e = escala(L-8)
            assert v > 0
            x = 25781*v+1

            def basta(t):
                a = e+32-t//2500
                return (x << a) <= raices[t % 2500]*2**164

            bajo = e < 65537 and x <= 1 << (65700-e)
            sin.append(int(bajo or basta(L*593)))
            con.append(int(bajo or basta(L*593+100)))
            if j == 4:
                assert basta(237214*L//400)
                if L == 280697:
                    assert not basta(237213*L//400+1)
                if L <= 276284:
                    assert bajo
        resultado[j] = sin, con
        assert not j or all(u <= v for u, v in zip(resultado[j-1][1], con))
    assert (con.count(0), con.index(0), con.rindex(0)) == (29609, 71, 315966-276214)
    return resultado


def verificar(datos, base):
    eventos, valores = datos
    evidencia = (AQUI/'evidencia_fase_constante.txt').read_text().splitlines()
    for y, sube, g in eventos:
        assert 'Frontera {} {} {}'.format(int((y-1)*10**9), g[0][0], 'abre' if sube else 'cierra') in evidencia
        if sube and g[0][0] <= 126925:
            assert g[0][0] > 12930 and y < F(27601, 27600)
            assert y < F(22001*3**158670, 22000 << 251486)
        if g[0][0] <= 11876:
            assert not F(31001, 31000) <= y <= F(27601, 27600)
    assert 92000*2**377229 > 92001*3**238005
    assert 27600*3**159335 > 27601*2**252540
    assert 31000*3**238670 > 31001*2**378283
    assert 2*126797+128 <= 276206 and 390159 < 4*125743
    raices = list(tabla_raices())
    casos = {k: revisar(valores, k, raices) for k in (103, 128)}
    largo = {}
    for linea in (AQUI/'longitudes_fase_constante_20261214.jsonl').read_text().splitlines():
        p = json.loads(linea)
        s, j = p['serie'], p['plazo']
        assert (s, j) not in largo and p['indice'] == 2372 and p['fecha'] == '2026-12-14'
        assert p['primero'] == 276214 and p['total'] == 476131
        a, b = casos[128][j]
        if s == 'abc_enlace_constante':
            a = casos[103][j][1]
        else:
            assert s == 'abc_margen_constante'
        z = zlib.decompress(base64.b64decode(p['datos'], validate=True))
        assert hashlib.sha256(z).hexdigest() == p['sha256']
        assert z == bytes(x+2*y for x, y in zip(a, b))+b'\x03'*(752344-390167)
        largo[s, j] = z
    assert len(largo) == 10
    restos = {}
    for linea in (AQUI/'restos_fase_constante_20261214.jsonl').read_text().splitlines():
        p = json.loads(linea)
        j, l = p['indice'], p['plazo']
        assert (j, l) not in restos and p['serie'] == 'abc_resto_constante' and 1 <= j <= 4
        assert p['fecha'] == '2026-12-14' and p['total'] == 2500
        v = [None]*2500
        for i, grupo in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
            for r in p[grupo]:
                assert 0 <= r < 2500 and v[r] is None
                m = l+(r-l) % 2500-276214
                assert i == all(casos[128][0][1][m::2500])+2*all(casos[128][j][1][m::2500])
                v[r] = i
        assert None not in v
        restos[j, l] = v
    assert len(restos) == 64
    if base:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            for (s, j), votos in largo.items():
                pos = 276214
                for a, codigos in db.execute("""SELECT primero,codigos FROM fase3longitudes
                               WHERE serie=? AND indice=2372 AND plazo=? ORDER BY primero""", (s, j)):
                    assert a == pos
                    assert bytes(map(int, codigos)) == votos[a-276214:a-276214+len(codigos)]
                    pos += len(codigos)
                assert pos == 752345
            for k in casos:
                v = ''.join(f[0] for f in db.execute("""SELECT codigos FROM fase3longitudes WHERE
                            serie='abc_fase_itinerario' AND indice=? AND plazo=4 ORDER BY primero""", (k,)))
                assert bytes(int(x)//2 for x in v) == casos[k][0][1]+b'\x01'*(752344-390167)
            n = 0
            for j, l, r, c in db.execute("""SELECT indice,plazo,resto,formula+2*copa
                                     FROM fase3clases WHERE serie='abc_resto_constante'"""):
                assert restos[j, l][int(r)] == c
                n += 1
            assert n == 160000
    print('Verificadas las 31 fronteras, los 4761310 votos de longitud y los 160000 de resto.',
          'Con base.' if base else 'Sólo lotes.')


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path)
    lector.add_argument('--procesos', type=int, choices=range(1, 23), default=1)
    args = lector.parse_args()
    verificar(generar(args.procesos), args.base)
