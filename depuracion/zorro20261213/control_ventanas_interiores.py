"""Ventanas interiores antes de uno y cuatro. Pasado, futuro y elección de fase."""
from argparse import ArgumentParser
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_enlace_cortes import CORTES, MAXIMO, PUNTOS, avanzar, filtrar, grabar
from control_retorno_estrecho import capas, diagrama
from control_reloj_cuatro import firmas

AQUI = Path(__file__).resolve().parent
RADIO = 64
TOPE = CORTES[-1]+MAXIMO
TASA = {1: 23715, 4: 10472}
PLAZO = {1: 103, 4: 95}
MALLA = 22000
FINA = 270000


def pasado():
    # Retroceder desde el exponente bajo de la franja. Al ir hacia
    # atrás la pendiente se duplica y el peso puede bajar en uno.
    a = 3**14
    d = 1 << 21
    for _ in range(RADIO+1):
        b = (MALLA+1)*a*1000000
        piso = 999999*d*MALLA
        assert piso < b <= 3*piso and 18*a > 17*d
        yield 2*b > 3*piso, 6*a < 17*d, b <= 2*piso
        a *= 2
        if 2*b > 3*piso:
            d *= 3


def entradas(n, arcos):
    franjas = list(pasado())
    for h in range(RADIO+1):
        v = [1]*n
        for f in franjas[h:0:-1]:
            v = avanzar(arcos[f], v)
        yield [int(x > 0) for x in filtrar(arcos[franjas[0]], v)]


def perfil(arcos, franjas, inicio, corte, huella):
    u = inicio
    v = [a*b for a, b in zip(inicio, corte)]
    for f in franjas[:MAXIMO+1]:
        fila = arcos[f]
        x, y = 0, 1
        for w in (v, u):
            for z in filtrar(fila, w):
                grabar(huella, z)
        for i, _ in fila:
            assert u[i] or not v[i]
            if v[i]*y > u[i]*x:
                x, y = v[i], u[i]
        yield x, y
        v, u = avanzar(fila, v), avanzar(fila, u)


def recuento(j, registrar_final=None):
    n, arcos = diagrama(j)
    previos = list(entradas(n, arcos))
    inicio = previos[-1]
    for a, b in zip(previos, previos[1:]):
        assert all(x >= y for x, y in zip(a, b))
    assert sum(inicio) == (87 if j == 1 else 34)
    ancho = list(capas(MALLA, TOPE+RADIO))
    fino = list(capas(FINA, CORTES[1]))
    assert (FINA+1)*3**79335 > FINA << CORTES[0]
    assert ancho[:MAXIMO+1] == fino[:MAXIMO+1]
    assert ancho[0] == next(pasado())
    for corte, fs, salto in [(CORTES[0], ancho, 79335), (CORTES[1], ancho, 80000),
                             (CORTES[1], fino, 80000)]:
        assert sum(f[2] for f in fs[:corte]) == salto and fs[corte][:2] == (True, True)

    @lru_cache(None)
    def prolongables(grupo):
        v = filtrar(arcos[grupo[-1]], [1]*n)
        for f in grupo[-2::-1]:
            w = [0]*n
            for i, hijos in arcos[f]:
                w[i] = int(any(v[t] for t in hijos))
            v = w
        return tuple(i for i in range(n) if v[i])

    base = hashlib.sha256()
    huella = hashlib.sha256()
    columnas = []
    cargos = [[], []]
    v = inicio
    for l in range(TOPE+1):
        a = filtrar(arcos[ancho[l]], v)
        if l in CORTES:
            columnas.append(a)
        finales = prolongables(tuple(ancho[l:l+RADIO+1]))
        for grupo, total in enumerate((sum(a), sum(a[t] for t in finales))):
            grabar(base, total)
            assert total > 0
            if grupo == 1 and registrar_final is not None:
                registrar_final(l, total)
            cargos[grupo].append((total-1).bit_length()-TASA[j]*l//100000)
        v = avanzar(arcos[ancho[l]], v)
    v = inicio
    for f in fino[:-1]:
        v = avanzar(arcos[f], v)
    columnas.append(filtrar(arcos[fino[-1]], v))
    perfiles = [list(perfil(arcos, ancho, inicio, v, huella)) for v in columnas]
    for grupo in perfiles:
        assert all(x*v >= y*u for (x, y), (u, v) in zip(grupo, grupo[1:]))
    return previos, cargos, list(zip(*perfiles)), base.hexdigest(), huella.hexdigest()


def normalizar(fila, r, fina):
    (a, b), (c, d) = fila[0], fila[2 if fina else 1]
    return a, b << (r*CORTES[0]//100000), c, d << (r*CORTES[1]//100000)


def cabe(fila, r, fina):
    a, b, c, d = normalizar(fila, r, fina)
    return a*d+b*c <= b*d


def emitir(serie, j, k, xs, ys):
    p = punto('abc_'+serie+'_interior', j, k, xs, ys)
    if serie not in ('entrada', 'tasa', 'fase') or k in (0, 1, 6, 8, 12, 13, 21, 29, 37, 39, 40,
                                                         46, 49, 57, 64, 65, 76, 92, 94, 95, 102, 103, 128):
        print(serie, j, k, p['total'], len(p['formula'])+len(p['ambas']),
              len(p['copa'])+len(p['ambas']), p['total']-len(p['ninguna']), len(p['ninguna']))
    return p


def cargar(db, nombre, indice):
    sql = """SELECT plazo,resto,copa FROM fase3clases WHERE serie=? AND indice=?"""
    return {(k, int(t)): c for k, t, c in db.execute(sql, ('abc_'+nombre+'_enlace', indice))}


def rondas(db, j, datos):
    previos, cargos, filas, base, huella = datos
    r = TASA[j]
    print('Huellas', j, base, huella)
    print('Cargos', j, [(max(v), v.index(max(v))) for v in cargos])
    assert [(max(v), v.index(max(v))) for v in cargos] == (
        [(14, 2449), (13, 3411)] if j == 1 else [(17, 4488), (14, 4477)])
    print('Votos con N, fórmula, segunda regla, unión y preguntas')
    firmas_j = sorted(firmas('Una' if j == 1 else 'MarcaCuatro'))
    claves = [(b, z, c) for b in (0, 1) for z, c, _ in firmas_j]
    xs = [i for i, v in enumerate(previos[0]) if v]
    for h, vivos in enumerate(previos):
        proyeccion = {claves[i] for i in xs if vivos[i]}
        ys = [int(claves[i] not in proyeccion)+2*(not vivos[i]) for i in xs]
        yield emitir('entrada', j, h, xs, ys)
    xs = list(range(26))
    for l in (0, 8, 64, 128, 1024, 2448, 2449, 3410, 3411, 4476, 4477, 4487, 4488,
              8192, 24727, 25781, 125743, 126797, TOPE):
        a, b = (max(v[:l+1]) for v in cargos)
        yield emitir('cargo', j, l, xs, [int(t >= a)+2*(t >= b) for t in xs])
    ant = cargar(db, 'tasa', j)
    repartos = cargar(db, 'reparto', j)
    assert len(ant) == 129*31 and len(repartos) == len(PUNTOS)*1001
    assert next(k for k, f in enumerate(filas) if cabe(f, r, True)) == PLAZO[j]
    assert not cabe(filas[-1], r-1, True) and not cabe(filas[-1], r, False)
    x, u, y, v = normalizar(filas[PLAZO[j]], r, True)
    t, d = (83, 100) if j == 1 else (15, 16)
    assert d*x <= t*u and d*y <= (d-t)*v
    for k, f in enumerate(filas):
        xs = list(range(r-5, r+26))
        anterior = [ant[k, t] for t in xs]
        sin = [cabe(f, t, False) for t in xs]
        con = [cabe(f, t, True) for t in xs]
        assert not ant[k, r]
        for nombre, viejo in (('tasa', anterior), ('fase', sin)):
            yield emitir(nombre, j, k, xs, [a+2*b for a, b in zip(viejo, con)])
        if k in PUNTOS or k in (94, 95, 102, 103, 110, 111, 114, 122):
            xs = list(range(1001))
            for tasa in ((r, r+1) if k in PUNTOS else (r,)):
                a, b, c, d = normalizar(f, tasa, True)
                ys = [(repartos[k, t] if tasa > r else 0)
                      +2*(a*1000 <= b*t and c*1000 <= d*(1000-t)) for t in xs]
                print('Rama', tasa, k, 1000000*a//b, 1000000*c//d, -(-1000*a//b), 1000-(-(-1000*c//d)))
                yield emitir('reparto', tasa, k, xs, ys)


def largos(db):
    anteriores = cargar(db, 'largo', 65536)
    xs = sorted({l for _, l in anteriores} | set(range(276241, 276265)) |
                set(range(521810, 522057)) | set(range(752338, 752352)))
    assert len(anteriores) == 8910
    for indice in (65536, 237200, 237240, 237245, 237250, 237260, 237265, 237270, 237275, 237300):
        for k in range(9):
            ys = []
            for l in xs:
                meta = 65536 if indice == 65536 else indice*l//1000000
                viejo = 23716*(l-k)//100000+32 <= meta
                nuevo = 23715*(l-k)//100000+28 <= meta
                if indice == 65536 and (k, l) in anteriores:
                    assert viejo == anteriores[k, l]
                ys.append(int(viejo)+2*nuevo)
            yield emitir('largo', indice, k, xs, ys)


def exponentes(db):
    anteriores = cargar(db, 'exponente', 1000)
    xs = list(range(1001))
    assert len(anteriores) == 23023
    for k in sorted({k for k, _ in anteriores} | {52, 53, 58, 59, 1082, 1083}):
        z = 5300-k
        ys = []
        for t in xs:
            viejo = 100000000 >= 23727*z or 50000*t >= 5243*z
            if (k, t) in anteriores:
                assert anteriores[k, t] == viejo
            nuevo = 10**9 >= 237245*z or 10**6*t >= 104822*z
            ys.append(int(viejo)+2*nuevo)
        yield emitir('exponente', 1000, k, xs, ys)


def tramos():
    # L=2500m+v. Las dos condiciones de supervivencia dan una sola
    # banda entera en m. El corte inferior es común a los dos métodos.
    xs = list(range(2500))
    finales = []
    for r, b in ((23716, 32), (23715, 28)):
        for k in range(9):
            extremos = []
            for v in xs:
                base = r*(v-k)
                minimo = max(-((v-276214)//2500), -((base-(65537-b)*100000)//(2500*r)))
                maximo = min((752344-v)//2500,
                             (base+100000*(b-1-593*v//2500))//(59300000-2500*r))
                assert minimo <= maximo
                extremos.append((2500*minimo+v, 2500*maximo+v, maximo-minimo+1))
            a = min(t[0] for t in extremos)
            z = max(t[1] for t in extremos)
            n = sum(t[2] for t in extremos)
            print('Intervalo', r, k, a, z, 476131-n, n, z-a+1-n)
            if k == 8:
                finales.append([t[1] for t in extremos])
    for u in (276214, 499999, 500000, 505000, 510000, 515000, 520000, 521000, 521816, 521817,
              521818, 522056, 725000, 730000, 740000, 750000, 752343, 752344, 752345):
        yield emitir('tramo', 2372, u, xs, [int(a < u)+2*(b < u) for a, b in zip(*finales)])


def guardar(base, datos, salida):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        filas = [*rondas(db, 1, datos[0]), *rondas(db, 4, datos[1]), *largos(db), *exponentes(db), *tramos()]
    for serie in sorted({p['serie'] for p in filas}):
        ps = [p for p in filas if p['serie'] == serie]
        print(serie, len(ps), sum(p['total'] for p in ps), 'sólo fórmula', sum(len(p['formula']) for p in ps))
    print('Puntos, cruces, votos', len(filas), len(filas)-len({(p['serie'], p['indice']) for p in filas}),
          sum(p['total'] for p in filas))
    if salida:
        salida.write_text(''.join(json.dumps(p, separators=(',', ':'))+'\n' for p in filas), encoding='utf-8')


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    lector.add_argument('--procesos', type=int, choices=(1, 2), default=1)
    args = lector.parse_args()
    if args.procesos == 2:
        from multiprocessing import Pool
        with Pool(2) as grupo:
            datos = grupo.map(recuento, (1, 4))
    else:
        datos = list(map(recuento, (1, 4)))
    guardar(args.base, datos, args.salida)
