"""Contraste de continuaciones por sitios enteros y predecesores."""
from argparse import ArgumentParser
import base64
from collections import defaultdict
import hashlib
import json
from pathlib import Path
import sqlite3
import zlib

import numpy as np

from verificar_fase_constante import calcular_capas, generar
from verificar_itinerarios import tabla_raices
from verificar_cupo_resto import diagrama

AQUI = Path(__file__).resolve().parent


def estructura():
    tipos, padres = diagrama('Una')
    n = len(tipos)
    capas, _ = calcular_capas()
    w = 0
    pesos = []
    llaves = []
    for salto, _, mascara in capas:
        w += salto
        pesos.append(w)
        llaves.append((salto, mascara))
    tablas = {}
    for salto, mascara in set(llaves):
        red = {}
        for i in range(2*n):
            alto, k = divmod(i, n)
            if not mascara & (1 << (4*alto+tipos[k])):
                continue
            pre = []
            for j in padres[k]:
                a, r = divmod(j, n)
                e = alto+salto-a
                if e in (0, 1):
                    pre.append((e*n+r, a))
            red[i] = pre
        tablas[salto, mascara] = red
    return llaves, pesos, tablas


def prefijos(pasos, tope):
    # Primero llegar desde la primera fecha. Después, desde los finales,
    # retener los predecesores con alguna prolongación.
    pasado = [set(pasos[0])]
    for red in pasos[1:]:
        pasado.append({i for i, pares in red.items() if any(u in pasado[-1] for u, _ in pares)})
    actual = {i: None for i in pasado[-1]}
    for t in range(tope+128, 64, -1):
        anterior = defaultdict(list)
        bits = 65+tope-t
        if bits > 0:
            mod = 1 << bits
            inversa = (1+(1 if bits % 2 else 2)*mod)//3
            assert inversa*3 % mod == 1
        for i, v in actual.items():
            for u, a in pasos[t][i]:
                if u not in pasado[t-1]:
                    continue
                if bits <= 0:
                    anterior[u].append(None)
                elif a:
                    anterior[u].append(((v+v+mod-1)*inversa) % mod)
                else:
                    anterior[u].append(v+v)
        if bits < 0:
            actual = {i: None for i in anterior}
        elif bits == 0:
            actual = {i: np.zeros(1, dtype=np.uint64) for i in anterior}
        else:
            actual = {i: np.concatenate(v) if len(v)>1 else v[0] for i, v in anterior.items()}
    for e in range(2):
        lista = [v for i, v in actual.items() if i//190 == e]
        if not lista:
            yield np.empty(0, dtype=np.uint64)
            continue
        # numpy.unique descarta los inicios repetidos entre ternas.
        yield np.unique(np.concatenate(lista))


def rotar(v, q, bits):
    # Descomponer el factor y la entrada en dos mitades. Los productos
    # que se retienen y sus sumas están por debajo de 2^55.
    k = bits//2
    m = 1 << k
    u, t = divmod(q, m)
    x, y = v >> k, v & (m-1)
    z = y*t+(((x*t+y*u) & (m-1)) << k)
    return np.sort(z % (m*m))


def intervalos(v, bits):
    mod = 1 << bits
    if len(v) <= 1:
        return [mod]*8
    saltos = np.diff(np.append(v, np.uint64(int(v[0])+mod)))
    assert int(saltos.sum()) == mod and int(saltos.min()) > 0
    largos = saltos.copy()
    g = [int(largos.min())]
    for m in range(2, 9):
        if m >= len(v):
            g.append(mod)
        else:
            largos += np.roll(saltos, 1-m)
            g.append(int(largos.min()))
    return g


def iniciar(tablas):
    global TABLAS
    TABLAS = tablas


def certificar(tarea):
    llaves, grupo = tarea
    h = len(llaves)-129
    conjuntos = tuple(prefijos([TABLAS[x] for x in llaves], h))
    niveles = [p for p in (24, 32, 40, 46, 52) if p <= h]
    datos = {p: [np.unique(u % (1 << p)) if p != h else u for u in conjuntos] for p in niveles}
    for l, z, w, filas in grupo:
        assert [f[0] for f in filas] == niveles
        for p, a, b, g in filas:
            limites = [2**p]*8
            for e, v in enumerate(datos[p]):
                assert (a, b)[e] == len(v)
                q = pow(3, 2**(p-2)-w-e-3, 2**p)
                assert q*pow(3, w+e+3, 2**p) % 2**p == 1
                t = intervalos(rotar(v, q, p), p)
                limites = list(map(min, zip(limites, t)))
            assert limites == g, (l, p, limites, g)
    return len(grupo)


def contrastar(lista, procesos):
    llaves, pesos, tablas = estructura()
    grupos = defaultdict(list)
    for l, z, w, filas in lista:
        assert w == pesos[l]
        h = filas[-1][0]
        grupos[tuple(llaves[l-64:l+h+65])].append((l, z, w, filas))
    tareas = sorted(grupos.items(), key=lambda t: -len(t[1])*len(t[0]))
    if procesos > 1:
        from multiprocessing import Pool
        with Pool(procesos, initializer=iniciar, initargs=(tablas,)) as grupo:
            return sum(grupo.imap_unordered(certificar, tareas))
    iniciar(tablas)
    return sum(map(certificar, tareas))


def repetir(lista, datos):
    # Verificar los costes con la segunda tabla de raíces. En vez de
    # probar un intervalo ascendente, buscar su primer punto por bisección.
    raices = list(tabla_raices())
    pesos = [v[0][126926:126926+39753] for k, v in datos[1].items() if isinstance(k, int)]
    assert len(pesos) == 16
    zs = list(map(sum, zip(*pesos)))

    def prueba(l, m, L, extra):
        e = 4743*l//20000
        x = (25781*m*zs[l-276206] << 132)+1
        if e <= 65536 and x <= 1 << (65700-e):
            return 2
        t = 593*L+extra
        return int(x << (32+e-t//2500) <= raices[t % 2500] << 164)

    assert [v[0] for v in lista] == [l for l in range(276206, 315959)
                                    if (l-276206) % 6 == 0 or 276246 <= l <= 276276]
    prev = bytearray(int(prueba(l, 1, l+8, 100) > 0) for l in range(276206, 315959))
    assert (prev.count(0), prev.index(0), prev.rindex(0)) == (29609, 71, 39752)
    primero = bytearray([1]*71+[0]*57)
    horizontes = [0, 24, 32, 40, 46, 52]
    votos = {(h, m, k): prev.copy() for h in horizontes for m in range(1, 9) for k in (0, 100)}
    separa = {(h, m): primero.copy() for h in horizontes for m in (1, 8)}
    sin_base = bytearray(39753)
    for l, z, _, niveles in lista:
        assert zs[l-276206] == z
        h = 52
        if l > 276276:
            if prueba(l, 1, l+19, 100):
                h = 46
            if prueba(l, 1, l+15, 100):
                h = 40
            if prueba(l, 1, l+10, 100):
                h = 32
        assert [p for p, *_ in niveles] == [x for x in horizontes if 0 < x <= h]
        for p, a, b, g in niveles:
            assert a+b > 0 and len(g) == 8
            for m, delta in enumerate(g, 1):
                d = 0
                while 2**(d+1) <= delta:
                    d += 1
                assert 0 < delta <= 2**p
                tope = min(315966, l+8+d)
                if prueba(l, m, tope, 0) == 2:
                    assert tope <= 276341
                    for limite in (1, 8):
                        if m <= limite:
                            separa[p, limite][l-276206:tope-276213] = bytes([1])*(tope-l-7)
                for extra in (0, 100):
                    izq, der = l+8, tope+1
                    while izq < der:
                        centro = (izq+der)//2
                        if prueba(l, m, centro, extra):
                            der = centro
                        else:
                            izq = centro+1
                    if izq <= tope:
                        assert prueba(l, m, izq, extra)
                        tramo = slice(izq-276214, tope-276213)
                        votos[p, m, extra][tramo] = bytes([1])*(tope-izq+1)
                        if m <= 4 and extra == 0:
                            sin_base[tramo] = bytes([1])*(tope-izq+1)
                    if izq != l+8:
                        assert not prueba(l, m, izq-1, extra)
    assert all(sin_base)

    def unir(x, y):
        return bytearray(a|b for a, b in zip(x, y))

    for h, p in zip(horizontes, horizontes[1:]):
        for m in (1, 8):
            separa[p, m] = unir(separa[h, m], separa[p, m])
        for m in range(1, 9):
            for k in (0, 100):
                v = unir(votos[p, m, k], votos[h, m, k])
                votos[p, m, k] = v if m == 1 else unir(v, votos[p, m-1, k])
    assert separa[52, 8] == bytearray([1]*93+[0]*35)
    assert votos[52, 3, 100].count(0) == 1 and not votos[52, 3, 100][286196-276214]
    assert all(votos[52, 4, 0])
    return votos, separa, prev


def comprobar(votos, separa, prev, base):
    largos = {}
    for linea in (AQUI/'longitudes_continuaciones_20261214.jsonl').read_text().splitlines():
        fila = json.loads(linea)
        s, i, t = fila['serie'], fila['indice'], fila['plazo']
        assert (s, i, t) not in largos and fila['fecha'] == '2026-12-14'
        assert (fila['primero'], fila['total']) == (276214, 476131)
        if s == 'abc_sitios_continuacion':
            assert i in (2, 4, 8)
            x, y = votos[t, 1, 100], votos[t, i, 100]
        else:
            assert s == 'abc_margen_continuacion' and i in (32, 40, 46, 52)
            x, y = votos[i, t, 0], votos[i, t, 100]
        datos = zlib.decompress(base64.b64decode(fila['datos'], validate=True))
        assert hashlib.sha256(datos).hexdigest() == fila['sha256']
        assert datos == bytes(u+2*v for u, v in zip(x, y))+bytes([3])*(752344-315966)
        largos[s, i, t] = datos
    assert len(largos) == 50
    clases = {}
    for linea in (AQUI/'clases_continuaciones_20261214.jsonl').read_text().splitlines():
        fila = json.loads(linea)
        s, i, h = fila['serie'], fila['indice'], fila['plazo']
        assert fila['fecha'] == '2026-12-14'
        if s == 'abc_minimo_continuacion':
            assert i == 65536 and fila['total'] == 128
        else:
            assert s == 'abc_resto_continuacion' and i == 2372 and fila['total'] == 2500
        for c, etiqueta in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
            for x in fila[etiqueta]:
                assert (s, i, h, x) not in clases
                if i == 65536:
                    assert 276214 <= x <= 276341
                    u, v = (separa[h, m][x-276214] for m in (1, 8))
                else:
                    assert 0 <= x < 2500
                    u, v = (all(votos[h, m, 100][(x-276214) % 2500::2500]) for m in (1, 8))
                assert c == u+2*v
                clases[s, i, h, x] = c
    assert len(clases) == 15768
    if base:
        with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            for (s, i, t), votos in largos.items():
                pos = 276214
                for a, texto in db.execute("""SELECT primero,codigos FROM fase3longitudes
                    WHERE serie=? AND indice=? AND plazo=? ORDER BY primero""", (s, i, t)):
                    assert a == pos
                    assert bytes(map(int, texto)) == votos[a-276214:a-276214+len(texto)]
                    pos += len(texto)
                assert pos == 752345
            n = 0
            for s, i, t, x, c in db.execute("""SELECT serie,indice,plazo,resto,formula+2*copa
                                FROM fase3clases WHERE serie IN ('abc_minimo_continuacion',
                                'abc_resto_continuacion')"""):
                assert clases[s, i, t, int(x)] == c
                n += 1
            assert n == len(clases)
            anterior = ''.join(v for v, in db.execute("""SELECT codigos FROM fase3longitudes
                  WHERE serie='abc_enlace_constante' AND indice=2372 AND plazo=4 ORDER BY primero"""))
            assert anterior == ''.join('3' if u else '0' for u in prev)+'3'*(752344-315966)
    print('Verificados 23806550 votos de longitud y 15768 de clase.',
          'Con base.' if base else 'Sólo lotes.')


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--procesos', type=int, default=1)
    lector.add_argument('--base', type=Path)
    args = lector.parse_args()
    filas = [json.loads(f) for f in (AQUI/'testigos_continuaciones_20261214.jsonl').read_text().splitlines()]
    assert contrastar(filas, args.procesos) == len(filas) == 6652
    print('Todos los recuentos por altura y las ocho distancias por ventana y plazo coinciden.')
    comprobar(*repetir(filas, generar(args.procesos)), args.base)
