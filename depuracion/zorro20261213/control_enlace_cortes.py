"""Enlace de los dos cortes de Gatas y Ratón y ahorro de cifras del sitio."""
from argparse import ArgumentParser
from fractions import Fraction as F
import hashlib
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_parejas_locales import proyeccion
from control_retorno_estrecho import capas, diagrama

AQUI = Path(__file__).resolve().parent
CORTES = (125743, 126797)
TASA = {1: 23716, 4: 10473}
LIMITE = {1: 17, 4: 21}
PLAZO = {1: 65, 4: 92}
MAXIMO = 128
PUNTOS = (0, 2, 8, 16, 30, 38, 46, 49, 56, 57, 64, 65, 66, 72, 73, 74, 76, 84, 85, 91, 92, 93, 128)
MALLAS = (22000, 22143, 22144, 22159, 22160, 22161, 22200, 22500, 22906)
METAS = (65536, 237250, 237260, 237265, 237270, 237275, 237300, 237372, 237375, 237400)


def grabar(huella, x):
    b = x.bit_length()
    huella.update(b.to_bytes(2, 'big')+x.to_bytes((b+7)//8, 'big'))


def filtrar(fila, valores):
    v = [0]*len(valores)
    for i, _ in fila:
        v[i] = valores[i]
    return v


def avanzar(fila, valores):
    v = [0]*len(valores)
    for i, hijos in fila:
        if x := valores[i]:
            for u in hijos:
                v[u] += x
    return v


def perfil(filtros, arcos, inicial):
    # El primer camino llega al corte. Ambos vectores se reinician en la franja.
    v = inicial
    u = [1]*len(v)
    for f in filtros[:MAXIMO+1]:
        fila = arcos[f]
        a, b = filtrar(fila, v), filtrar(fila, u)
        x, y, sitio = 0, 1, -1
        for i, (p, q) in enumerate(zip(a, b)):
            assert q or not p
            if p*y > x*q:
                x, y, sitio = p, q, i
        yield x, y, sitio, a, b
        v = avanzar(fila, v)
        u = avanzar(fila, u)


def recuento(j):
    n, arcos = diagrama(j)
    filtros = list(capas(22000, CORTES[-1]+MAXIMO))
    assert [sum(f[2] for f in filtros[:c]) for c in CORTES] == [79335, 80000]
    assert filtros[0][:2] == (True, True)
    assert all(filtros[c][:2] == filtros[0][:2] for c in CORTES)
    base = hashlib.sha256()
    enlace = hashlib.sha256()
    cortes = {}
    v = [1]*n
    cargos = []
    for l, f in enumerate(filtros):
        a = filtrar(arcos[f], v)
        total = sum(a)
        grabar(base, total)
        if l == CORTES[-1]:
            lineas = (AQUI/'evidencia_retorno_estrecho.txt').read_text(encoding='utf-8').splitlines()
            assert f'Huella {j} 22000 {l+1} {base.hexdigest()}' in lineas
        cargos.append((total-1).bit_length()-TASA[j]*l//100000)
        if l in CORTES:
            cortes[l] = a
        v = avanzar(arcos[f], v)
    assert max(cargos) == LIMITE[j]
    columnas = []
    for c, inicial in cortes.items():
        columna = []
        for x, y, sitio, a, b in perfil(filtros, arcos, inicial):
            for valor in a+b:
                grabar(enlace, valor)
            columna.append((x, y, sitio))
        columnas.append(columna)
    return list(zip(*columnas)), max(cargos), cargos.index(max(cargos)), base.hexdigest(), enlace.hexdigest()


def admite(fila, r):
    (x, u, _), (y, v, _) = fila
    a, b = (r*c//100000 for c in CORTES)
    s, t = u << a, v << b
    fijo = 2*x <= s and 2*y <= t
    libre = x*t+y*s <= s*t
    return int(fijo)+2*int(libre)


def rondas(j, datos):
    perfiles, tope, donde, base, enlace = datos
    r = TASA[j]
    print('Cálculo, J, tasa, cargo, lugar, sumas, enlaces', j, r, tope, donde, base, enlace)
    assert all(f[jj][0]*h[jj][1] >= h[jj][0]*f[jj][1]
               for f, h in zip(perfiles, perfiles[1:]) for jj in (0, 1))
    assert next(k for k, f in enumerate(perfiles) if admite(f, r) & 2) == PLAZO[j]
    assert not admite(perfiles[-1], r-1)
    for k, f in enumerate(perfiles):
        (x, u, a), (y, v, b) = f
        s = u << (r*CORTES[0]//100000)
        t = v << (r*CORTES[1]//100000)
        if k == PLAZO[j]:
            if j == 1:
                assert 5*x <= 2*s and 5*y <= 3*t
            else:
                assert 4*x <= s and 4*y <= 3*t
        if k in PUNTOS:
            xs = list(range(1001))
            ys = [int(1000*x <= min(p, 1000-p)*s and 1000*y <= min(p, 1000-p)*t)
                  +2*(1000*x <= p*s and 1000*y <= (1000-p)*t) for p in xs]
            print('Reparto, J, pasos, estados, suelos en millonésimas, común, unión, quedan',
                  j, k, a, b, 1000000*x//s, 1000000*y//t, ys.count(3), 1001-ys.count(0), ys.count(0))
            yield punto('abc_reparto_enlace', j, k, xs, ys)
        xs = list(range(r-6, r+25))
        yield punto('abc_tasa_enlace', j, k, xs, [admite(f, w) for w in xs])


def cifras():
    assert 3**15601 < 2**24727 and 3**16266 > 2**25781
    assert 22906*3**665 < 22907 << 1054 and 22907*3**665 > 22908 << 1054
    for bits in range(7, 11):
        xs = [2*t+b for t in range(513, 1025) for b in (0, 1)]
        for m in MALLAS:
            ys = []
            for x in xs:
                t, bit = divmod(x, 2)
                u = 3**14*t*(m+30000000) << bits
                v = 81*m*29999999 << 21
                ys.append(int(3*u < v)+2*(3**bit*u < v))
            yield punto('abc_cifras_enlace', bits, m, xs, ys)


def cotas(db):
    sql = """SELECT indice,resto,copa FROM fase3clases
             WHERE serie='abc_margen_cortes' AND plazo=7"""
    anteriores = {(i, int(l)): c for i, l, c in db.execute(sql)}
    assert len(anteriores) == 4250
    xs = sorted({l for _, l in anteriores} | set(range(276101, 276241)))
    assert len(xs) == 990
    for indice in METAS:
        for bits in range(9):
            ys = []
            for l in xs:
                n = l-bits
                k = min(7, (n-1)//126797)
                antes = 23735*n//100000+16-14*k+(25782*3**k-1).bit_length()
                nuevo = 23716*n//100000+32
                t = 65536 if indice == 65536 else indice*l//1000000
                if not bits and (indice, l) in anteriores:
                    assert (antes <= t) == anteriores[indice, l]
                ys.append(int(antes <= t)+2*(nuevo <= t))
            yield punto('abc_largo_enlace', indice, bits, xs, ys)


def exponentes():
    xs = list(range(1001))
    for t in (0, 30, 49, 50, 51, 54, 55, 56, 57, 60, 100, 200, 300, 400, 500, 1000,
              1084, 1085, 1086, 1087, 1088, 1089, 1090):
        a = 5300-t
        ys = [int(250000000 >= 59343*a or 200*x >= 21*a)
              +2*(100000000 >= 23727*a or 50000*x >= 5243*a) for x in xs]
        yield punto('abc_exponente_enlace', 1000, t, xs, ys)


def razones(db):
    lineas = (AQUI/'evidencia_parejas_locales.txt').read_text(encoding='utf-8').splitlines()
    tasas = {}
    for linea in lineas[1:24]:
        d, e, r = map(int, linea.split()[:3])
        tasas[d, e] = r
    xs = list(range(1001))
    for alto in (0, 1):
        serie = 'abc_razon_alta' if alto else 'abc_razon_baja'
        for g in range(2370, 2375):
            a, b = proyeccion(tasas, g, True)
            fase = [t >= 1000*b if alto else t <= 1000*a for t in xs]
            if g in (2370, 2373, 2374):
                filas = db.execute("""SELECT resto,copa FROM fase3clases
                                      WHERE serie=? AND indice=1000 AND plazo=?""", (serie, g))
                assert dict(enumerate(fase)) == {int(t): c for t, c in filas}
            ys = [int(v or g == 2374)+2*int(v or g >= 2373) for v in fase]
            yield punto('abc_razon_enlace', 1+alto, g, xs, ys)


def ejecutar(base, procesos):
    if procesos == 2:
        from multiprocessing import Pool
        with Pool(procesos) as grupos:
            datos = grupos.map(recuento, (1, 4))
    else:
        datos = list(map(recuento, (1, 4)))
    filas = [*rondas(1, datos[0]), *rondas(4, datos[1]), *cifras(), *exponentes()]
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        filas.extend(cotas(db))
        filas.extend(razones(db))
    for p in filas:
        assert not p['formula']
        if p['serie'] == 'abc_largo_enlace' and p['plazo'] in (0, 7, 8) or (
            p['serie'] == 'abc_razon_enlace' or p['serie'] == 'abc_cifras_enlace' and p['indice'] == 8):
            print('Serie, índice, corte, N, F, unión, quedan', p['serie'], p['indice'], p['plazo'],
                  p['total'], len(p['ambas']), p['total']-len(p['ninguna']), len(p['ninguna']))
    for s in sorted({p['serie'] for p in filas}):
        grupo = [p for p in filas if p['serie'] == s]
        print(s, len(grupo), sum(p['total'] for p in grupo))
    print('Puntos, votos', len(filas), sum(p['total'] for p in filas))
    return filas


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    lector.add_argument('--procesos', type=int, choices=(1, 2), default=1)
    args = lector.parse_args()
    datos = ejecutar(args.base, args.procesos)
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in datos),
                               encoding='utf-8')
