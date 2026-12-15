"""Continuaciones de una palabra antes de la primera visita de uno."""
from argparse import ArgumentParser
import base64
from collections import defaultdict, Counter
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sqlite3
import zlib

import numpy as np

from control_bandas_fase3 import FECHA, punto
from control_itinerarios import INICIO, EXTREMO, techo, cubre, potencias
from control_fase_constante import TOPE, capas, diagrama, generar

AQUI = Path(__file__).resolve().parent
FIN = 315966
PLAZOS = (0, 24, 32, 40, 46, 52)
LIMITE = 8


def pesos(cuentas):
    # Una cota común, redondeada en unidades de 2^(S(l)-32).
    filas = [v[0][TOPE+1:TOPE+2+FIN-INICIO] for k, v in cuentas.items() if isinstance(k, int)]
    assert len(filas) == 16
    return list(map(sum, zip(*filas)))


def decidir(l, m, z, L, tabla, margen):
    e = techo(l)
    v = 25781*(m*z << 132)+1
    if e <= 65536 and v <= 1 << (65536+164-e):
        return 2
    return int(cubre(v, e, 593*L+margen, tabla))


def plan(zs, tabla):
    puntos = set(range(INICIO-8, FIN-7, 6)) | set(range(276246, 276277))
    for l in sorted(puntos):
        z = zs[l-INICIO+8]
        h = 52
        if l > 276276:
            for d, k in ((2, 32), (7, 40), (11, 46)):
                if decidir(l, 1, z, l+8+d, tabla, 100):
                    h = k
                    break
        yield l, z, h


def preparar():
    n, arcos = diagrama(1)
    franjas, _ = capas()
    exponentes = [0]
    for f in franjas:
        exponentes.append(exponentes[-1]+f[2])
    assert n == 380
    return arcos, franjas, exponentes


def iniciar(datos):
    global ARCOS, FRANJAS, PESOS
    ARCOS, FRANJAS, PESOS = datos


def sucesiones(pasos, h):
    # Las listas comienzan 64 fechas antes de l. No se pesa el pasado.
    datos = []
    for f in pasos[::-1]:
        tabla = {}
        for i, ts in ARCOS[f]:
            if not datos:
                tabla[i] = ts
            else:
                u = tuple(t for t in ts if t in datos[-1])
                if u:
                    tabla[i] = u
        datos.append(tabla)
    datos.reverse()
    vivos = set(datos[0])
    for fila in datos[:64]:
        vivos = {v for i in vivos for v in fila[i]}
    ini = [tuple(sorted(i for i in vivos if i//190 == e)) for e in (0, 1)]

    @lru_cache(None)
    def hijos(j, grupo):
        if not grupo:
            return np.empty(0, dtype=np.uint64)
        if j == h:
            return np.zeros(1, dtype=np.uint64)
        sig = [set(), set()]
        for i in grupo:
            for t in datos[64+j][i]:
                sig[t//190].add(t)
        v = []
        mod = 1 << (h-j)
        for e, t in enumerate(sig):
            if not t:
                continue
            a = e+pasos[64+j][2]-grupo[0]//190
            assert a in (0, 1)
            x = hijos(j+1, tuple(sorted(t)))
            # En el caso impar sólo importan los h-j bits bajos.
            v.append(((2*x-1)*pow(3, -1, mod)) & (mod-1) if a else 2*x)
        return np.concatenate(v) if len(v) > 1 else v[0]

    res = tuple(hijos(0, k) for k in ini)
    hijos.cache_clear()
    return res


def reducir(res, h):
    if not len(res):
        return res
    v = res & ((1 << h)-1)
    v.sort()
    return v[np.r_[True, v[1:] != v[:-1]]]


def distancias(v, h):
    mod = 1 << h
    g = [mod]*LIMITE
    if len(v):
        w = np.concatenate((v, mod+v[:LIMITE]))
        for m in range(1, min(LIMITE+1, len(v))):
            g[m-1] = int(np.min(w[m:]-w[:-m]))
    return g


def calcular(lista):
    h, entradas = lista
    l = entradas[0][0]
    pasos = FRANJAS[l-64:l+h+65]
    res = sucesiones(pasos, h)
    plazos = [p for p in PLAZOS if 0 < p <= h]
    por_plazo = {p: [reducir(x, p) for x in res] for p in plazos}
    assert all(len(x) == len(y) for x, y in zip(res, por_plazo[h]))
    resultados = []
    for l, z in entradas:
        assert pasos == FRANJAS[l-64:l+h+65]
        w = PESOS[l]
        datos = []
        for p, vs in por_plazo.items():
            gs = []
            mod = 1 << p
            for e, v in enumerate(vs):
                u = pow(3, -(w+e+3), mod)
                r = (v*u) & (mod-1)
                r.sort()
                gs.append(distancias(r, p))
            g = list(map(min, zip(*gs)))
            assert g[0] > 0 and g == sorted(g)
            datos.append([p, len(vs[0]), len(vs[1]), g])
        resultados.append([l, z, w, datos])
    return resultados


def continuar(zs, procesos):
    datos = preparar()
    grupos = defaultdict(list)
    for l, z, h in plan(zs, potencias()):
        grupos[h, tuple(datos[1][l-64:l+h+65])].append((l, z))
    tareas = [(h, x) for (h, _), x in grupos.items()]
    tareas.sort(key=lambda r: -r[0]*len(r[1]))
    if procesos > 1:
        from multiprocessing import Pool
        with Pool(procesos, initializer=iniciar, initargs=(datos,)) as grupo:
            filas = grupo.map(calcular, tareas, chunksize=1)
    else:
        iniciar(datos)
        filas = list(map(calcular, tareas))
    return sorted(v for fila in filas for v in fila)


def recuperar(db, zs, tabla):
    sql = """SELECT codigos FROM fase3longitudes WHERE serie='abc_enlace_constante'
             AND indice=2372 AND plazo=4 ORDER BY primero"""
    antes = ''.join(c for c, in db.execute(sql))
    assert len(antes) == EXTREMO-INICIO+1 and antes.count('0') == 29609
    v = bytearray(bool(decidir(l, 1, z, l+8, tabla, 100)) for l, z in enumerate(zs, INICIO-8))
    assert bytes(int(x == '3') for x in antes) == v+b'\x01'*(EXTREMO-FIN)
    return v


def medir(filas, zs, db):
    tabla = potencias()
    antes = recuperar(db, zs, tabla)
    sep = bytearray(decidir(l, 1, z, l+8, tabla, 0) == 2 for l, z in enumerate(zs[:128], INICIO-8))
    assert sep.index(0)+INICIO == 276285
    res = {}
    for p in PLAZOS:
        # Conservar la cobertura anterior en ambas reglas para las tablas.
        # Comprobar también el barrido de cero, sin usar esa cobertura.
        solo = bytearray(len(antes))
        por_m = {(m, t): antes.copy() for m in range(1, LIMITE+1) for t in (0, 100)}
        bajos = {1: sep.copy(), 8: sep.copy()}
        testigo = None
        for l, z, w, niveles in filas if p else ():
            nivel = next(x for x in reversed(niveles) if x[0] <= p)
            for m, g in enumerate(nivel[3], 1):
                fin = min(FIN, l+7+g.bit_length())
                for L in range(l+8, fin+1):
                    i = L-INICIO
                    a = decidir(l, m, z, L, tabla, 0)
                    if a:
                        solo[i] = 1
                        por_m[m, 0][i] = por_m[m, 100][i] = 1
                        if a == 2:
                            assert i < len(sep)
                            for b in bajos:
                                if m <= b:
                                    bajos[b][i] = 1
                            if testigo is None or L > testigo[0]:
                                testigo = (L, l, m, nivel[0], g)
                    elif decidir(l, m, z, L, tabla, 100):
                        por_m[m, 100][i] = 1
        for m in range(2, LIMITE+1):
            for t in (0, 100):
                for i, b in enumerate(por_m[m-1, t]):
                    if b:
                        por_m[m, t][i] = 1
        if p == 52:
            assert all(solo)
        fin = bajos[8].index(0)+INICIO
        print('Separación', p, INICIO+bajos[1].index(0), fin, testigo)
        print('Sin apoyo previo', p, solo.count(0))
        for m in range(1, LIMITE+1):
            a, b = por_m[m, 0], por_m[m, 100]
            print('Pendientes', p, m, a.count(0), b.count(0),
                  INICIO+b.index(0) if 0 in b else '-', INICIO+b.rindex(0) if 0 in b else '-')
            if p:
                prev = res[PLAZOS[PLAZOS.index(p)-1]][0][m, 100]
                assert all(x <= y for x, y in zip(prev, b))
        res[p] = por_m, bajos
    return res


def bloque(serie, k, t, a, b):
    datos = bytes(x+2*y for x, y in zip(a, b))+b'\x03'*(EXTREMO-FIN)
    assert len(datos) == EXTREMO-INICIO+1 and 1 not in datos
    return dict(serie=serie, fecha=FECHA, indice=k, plazo=t, primero=INICIO, total=len(datos),
                sha256=hashlib.sha256(datos).hexdigest(),
                datos=base64.b64encode(zlib.compress(datos, 9)).decode('ascii'))


def guardar(filas, zs, base, salida):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        resultados = medir(filas, zs, db)
    bloques, puntos = [], []
    for p, (cuentas, bajos) in resultados.items():
        a, b = cuentas[1, 100], cuentas[8, 100]
        for m in (2, 4, 8):
            bloques.append(bloque('abc_sitios_continuacion', m, p, a, cuentas[m, 100]))
        if p >= 32:
            for m in range(1, LIMITE+1):
                bloques.append(bloque('abc_margen_continuacion', p, m, cuentas[m, 0], cuentas[m, 100]))
        c = [x+2*y for x, y in zip(bajos[1], bajos[8])]
        puntos.append(punto('abc_minimo_continuacion', 65536, p, list(range(INICIO, INICIO+len(c))), c))
        d = [3]*2500
        for L, (x, y) in enumerate(zip(a, b), INICIO):
            d[L % 2500] &= x+2*y
        puntos.append(punto('abc_resto_continuacion', 2372, p, list(range(2500)), d))
        print('Restos abiertos', p, d.count(0)+d.count(2), d.count(0))
    print('Ventanas', len(filas), sorted(Counter(f[-1][-1][0] for f in filas).items()))
    print('Puntos, cruces, votos de longitud y de clase', len(bloques)+len(puntos),
          len(bloques)+len(puntos)-9, sum(x['total'] for x in bloques), sum(x['total'] for x in puntos))
    if salida:
        for nombre, lista in [('longitudes', bloques), ('clases', puntos), ('testigos', filas)]:
            ruta = salida/(nombre+'_continuaciones_20261214.jsonl')
            ruta.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in lista), encoding='utf-8')


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    lector.add_argument('--procesos', type=int, default=1)
    args = lector.parse_args()
    zs = pesos(generar(args.procesos)[1])
    guardar(continuar(zs, args.procesos), zs, args.base, args.salida)
