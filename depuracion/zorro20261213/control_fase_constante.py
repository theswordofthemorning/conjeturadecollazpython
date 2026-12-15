"""Gatas y Ratón. Mantener una misma fase a lo largo de las paridades."""
from argparse import ArgumentParser
from array import array
from fractions import Fraction as F
from functools import lru_cache
import base64
import hashlib
import json
from pathlib import Path
import sqlite3
import zlib

from control_bandas_fase3 import FECHA, punto
from control_itinerarios import C, D, INICIO, PASOS, EXTREMO, extremos, cubre, potencias, techo
from control_ventanas_interiores import TOPE, diagrama, entradas, perfil

AQUI = Path(__file__).resolve().parent
FIN = 390167
UNIDAD = 80
ANCHA = F(22001, 22000)


def capas():
    # Encerrar 3^p/2^(21+l) y decidir cada comparación en los dos extremos.
    unidad = 1 << 100
    x = z = 3**14 << 79
    p = 14
    franjas = []
    criticos = {}
    for l in range(FIN-8+65):
        def sobre(n, d, alto):
            if alto:
                a, b, c = 22001*x*d, 22001*z*d, 22000*n*unidad
            else:
                a, b, c = x*d, z*d, n*unidad
            assert a > c or b < c
            return a > c

        assert sobre(999999, 1000000, True) and not sobre(2999997, 1000000, True)
        assert sobre(17, 18, False)
        f = (sobre(2999997, 2000000, True), not sobre(17, 6, False),
             not sobre(1999998, 1000000, True))
        franjas.append(f)
        for h, (n, d) in enumerate(((999999, 1000000), (2999997, 2000000), (17, 6))):
            if sobre(n, d, True) and not sobre(n, d, False):
                y = F(n*(1 << (l+21)), d*3**p)
                assert 1 < y < ANCHA
                criticos.setdefault(y, []).append((l, h))
        a = 3 if f[2] else 1
        x = x*a//2
        z = (z*a+1)//2
        p += f[2]
    return franjas, sorted(criticos.items())


def matriz(franjas, n, arcos):
    @lru_cache(None)
    def futuro(grupo):
        x = [0]*n
        for i, _ in arcos[grupo[-1]]:
            x[i] = 1
        for f in grupo[-2::-1]:
            w = [0]*n
            for i, hijos in arcos[f]:
                w[i] = int(any(x[t] for t in hijos))
            x = w
        return tuple(i for i in range(n) if x[i])

    return [futuro(tuple(franjas[l:l+65])) if l <= TOPE or l >= INICIO-8 else ()
            for l in range(FIN-7)]


def preparar():
    n, arcos = diagrama(1)
    inicio = list(entradas(n, arcos))[-1]
    franjas, eventos = capas()
    assert len(eventos) == 31 and len({l for _, grupo in eventos for l, _ in grupo}) == 46
    for _, grupo in eventos:
        l, h = grupo[0]
        if h == 2:
            assert grupo == [(l, 2)]
        else:
            assert grupo == [(l, 0), (l+1, 1)]
            assert franjas[l:l+2] == [(False, True, True), (True, True, True)]
    assert min(l for _, grupo in eventos for l, _ in grupo) > 128
    assert [sum(f[2] for f in franjas[:c]) for c in (C, D)] == [79335, 80000]
    assert all(franjas[c][:2] == (True, True) for c in (C, D))
    return n, arcos, inicio, franjas, eventos, matriz(franjas, n, arcos)


def iniciar(datos):
    global CONTEXTO
    CONTEXTO = datos


def cierre(v, escala, l):
    return ((v-1) >> (techo(l)-escala+UNIDAD-32))+1


def recorrido(clave):
    n, arcos, inicio, franjas, eventos, finales = CONTEXTO
    # Para la fase constante se lee el límite por la derecha. El primer
    # umbral que admite el código debe haberse utilizado efectivamente.
    rangos = {'ancha': (1, ANCHA), 'tres': (F(92001, 92000), ANCHA),
              'alta': (F(27601, 27600), ANCHA), 'anterior': (1, F(67001, 67000)),
              'posterior': (F(31001, 31000), ANCHA), 'larga': (1, F(270001, 270000))}
    marca = -2
    if clave in rangos:
        bajo, alto = rangos[clave]
        hasta = TOPE if clave in ('ancha', 'alta') else D if clave == 'larga' else C
    else:
        bajo = alto = F(1) if clave == -1 else eventos[clave][0]
        if clave != -1:
            marca = eventos[clave][1][0][0]
        hasta = FIN-8

    cambios = {}
    for y, grupo in eventos:
        for l, h in grupo:
            if h == 0 and y > alto:
                cambios[l] = [a for a in arcos[franjas[l]] if a[0] >= 190]
            if h == 1 and y > alto:
                cambios[l] = arcos[False, True, True]
            if h == 2 and y < bajo:
                f = franjas[l]
                cambios[l] = arcos[f[0], False, f[2]]

    v = [x << UNIDAD for x in inicio]
    escala = 0
    valores = array('Q')
    coef = []
    for l in range(hasta+1):
        if l and not l % 128:
            bits = techo(l)-escala
            escala += bits
            red = (1 << bits)-1
            v = [(x+red) >> bits if x else 0 for x in v]
        if l in cambios:
            fila = cambios[l]
            for r in set(range(n)).difference(k for k, _ in fila):
                v[r] = 0
        else:
            fila = arcos[franjas[l]]
        if l <= TOPE or l >= INICIO-8:
            if l < marca:
                total = 0
            elif l == marca:
                total = sum(v[t] for t in finales[l] if t < 190)
            else:
                total = sum(v[t] for t in finales[l])
            valores.append(cierre(total, escala, l))

        if clave in rangos and clave != 'alta' and l == (D if clave == 'larga' else C):
            assert l not in cambios
            col = [x*b for x, b in zip(v, inicio)]
            for k, (a, b) in enumerate(perfil(arcos, franjas, inicio, col, hashlib.sha256())):
                if k in PASOS:
                    coef.append(cierre((a-1)//b+1, escala, l))
        w = [0]*n
        if l == marca:
            # Si no se usó el piso en l, aún puede usarse el de
            # 3/2 en l+1. Sólo se conserva este segundo caso restante.
            sin = {x for x, _ in arcos[False, True, True]}
            for r, hijos in fila:
                if v[r]:
                    for t in hijos:
                        if r < 190 or t not in sin:
                            w[t] += v[r]
        else:
            for r, hijos in fila:
                if x := v[r]:
                    for t in hijos:
                        w[t] += x
        v = w
    return valores, coef


def generar(procesos):
    datos = preparar()
    claves = [-1]+[i for i, (_, g) in enumerate(datos[4]) if g[0][1] == 0]
    claves += ['ancha', 'tres', 'alta', 'anterior', 'posterior', 'larga']
    if procesos > 1:
        from multiprocessing import Pool
        with Pool(procesos, initializer=iniciar, initargs=(datos,)) as grupo:
            filas = grupo.map(recorrido, claves, chunksize=1)
    else:
        iniciar(datos)
        filas = list(map(recorrido, claves))
    return datos[4], dict(zip(claves, filas))



def explorar(datos, k, fija, tabla):
    ancha, alta = [datos[a][0] for a in ('ancha', 'alta')]
    x, y, p, q, tres = [datos[a][1][PASOS.index(k)]
                         for a in ('ancha', 'larga', 'anterior', 'posterior', 'tres')]
    print('Factores', k, x, y, p, q, tres)
    assert 'Factores '+' '.join(map(str, (k, x, y, p, q))) in (AQUI/'evidencia_itinerarios.txt').read_text()
    escalones = [bytearray() for _ in range(5)]
    sin_margen = [bytearray() for _ in range(5)]
    testigo = []
    umbral = D+k
    for L in range(INICIO, FIN+1):
        l = L-8
        e = techo(l)
        n = 2+int(l >= 2*C+umbral)
        u = l-n*C
        assert umbral-C <= u < umbral
        a = x**(n-1) << (164-32*(n+1)+29819*n+techo(u)-e)
        b = a*(x if n == 2 else tres)
        anterior = nuevo = 0
        for m in (2, 3):
            t = l-D-(m-1)*C
            if k <= t < umbral:
                # Si se termina por un corto, ya tuvo que caber D+k
                # al empezar ese corto. Si se termina por D, basta k.
                precio = p**(m-1)
                if t >= umbral-C:
                    precio += sum(p**j*q**(m-1-j) for j in range(m-1))
                w = precio*y << (164-32*(m+1)+29819*(m-1)+30069+techo(t)-e)
                anterior += w*ancha[t]
                nuevo += w*alta[t]
        valores = (a*x*ancha[u]+anterior, b*ancha[u]+anterior, b*ancha[u]+nuevo,
                   b*fija[u]+nuevo, fija[TOPE+1+L-INICIO] << 132)
        for j, v in enumerate(valores):
            r = 25781*v+1
            sep = e <= 65536 and r <= 1 << (65536+164-e)
            sin_margen[j].append(int(not (sep or cubre(r, e, 593*L, tabla))))
            escalones[j].append(int(not (sep or cubre(r, e, 593*L+100, tabla))))
            if j == 4:
                assert cubre(r, e, 237214*L//400, tabla)
                if not cubre(r, e, 237213*L//400+1, tabla):
                    testigo.append(L)
                if L < 276285:
                    assert sep
    assert 280697 in testigo
    print('Prueba más exigente', len(testigo), testigo[:3])
    for j, (v, w) in enumerate(zip(escalones, sin_margen)):
        peor = [i for i, (r, s) in enumerate(zip(escalones[j-1], v), INICIO) if j and r < s]
        assert not peor
        print('Escalón', k, j, sum(w), sum(v), INICIO+v.index(1), INICIO+v.rindex(1), len(peor), peor[:4])
    return escalones, sin_margen


def medir(datos, db):
    eventos, cuentas = datos
    d = F(3**79335, 2**C)
    g = F(3**80000, 2**D)
    assert 2*D+128 <= INICIO-8 and FIN-8 < 4*C
    assert 1/d**3 > F(92001, 92000) and g*d > F(27601, 27600) and g*d**2 > F(31001, 31000)
    assert ANCHA*d*d < F(26001, 26000) and ANCHA*d**3 < F(29001, 29000)
    for y, grupo in eventos:
        l, h = grupo[0]
        print('Frontera', int(10**9*(y-1)), l, 'abre' if h == 0 else 'cierra')
        if h == 0:
            assert l > TOPE or y < ANCHA*d*d
            assert l > FIN-8-3*C
            assert l > TOPE or y < F(27601, 27600)
        if l <= FIN-8-2*C-D:
            assert not F(31001, 31000) <= y <= F(27601, 27600)
    fijas = [v[0] for a, v in cuentas.items() if isinstance(a, int)]
    assert len(fijas) == 16
    fija = list(map(sum, zip(*fijas)))
    tabla = potencias()
    filas = {}
    for k in PASOS:
        filas[k] = explorar(cuentas, k, fija, tabla)
        sql = """SELECT codigos FROM fase3longitudes WHERE serie='abc_fase_itinerario'
                 AND indice=? AND plazo=4 ORDER BY primero"""
        antiguo = ''.join(c for c, in db.execute(sql, (k,)))
        assert len(antiguo) == EXTREMO-INICIO+1
        assert bytes(int(int(c)<2) for c in antiguo) == filas[k][0][0]+bytes(EXTREMO-FIN)
    assert filas[103][0][-1] == filas[128][0][-1]
    return filas


CORTES = (276214, 300000, 304160, 310000, 315965, 315966, 315967, 350000,
          378394, 378419, 385931, 385932, 385948, 385949, 389113, 389114)


def bloque(serie, j, u, v):
    datos = bytes(3-x-2*y for x, y in zip(u, v))+bytes([3])*(EXTREMO-FIN)
    n = EXTREMO-INICIO+1
    assert len(datos) == n
    print('Longitudes', serie, j, n-sum(u), n-sum(v), n-datos.count(0), datos.count(0),
          datos.count(1), datos.count(2))
    return dict(serie=serie, fecha=FECHA, indice=2372, plazo=j, primero=INICIO, total=n,
                sha256=hashlib.sha256(datos).hexdigest(),
                datos=base64.b64encode(zlib.compress(datos, 9)).decode('ascii'))


def guardar(datos, base, salida):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        filas = medir(datos, db)
    bloques, puntos = [], []
    escalones, sin_margen = filas[128]
    anterior = extremos(escalones[0])
    for j, v in enumerate(escalones):
        bloques.append(bloque('abc_enlace_constante', j, filas[103][0][j], v))
        bloques.append(bloque('abc_margen_constante', j, sin_margen[j], v))
        if j:
            actual = extremos(v)
            for L in CORTES:
                codigos = [(a < L)+2*(b < L) for a, b in zip(anterior, actual)]
                puntos.append(punto('abc_resto_constante', j, L, list(range(2500)), codigos))
                print('Restos', j, L, codigos.count(3), 2500-codigos.count(0), codigos.count(0))
    print('Puntos, cruces, votos de longitud y de resto', len(bloques)+len(puntos),
          len(bloques)+len(puntos)-6, sum(x['total'] for x in bloques), sum(x['total'] for x in puntos))
    if salida:
        for nombre, lista in [('longitudes', bloques), ('restos', puntos)]:
            ruta = salida/(nombre+'_fase_constante_20261214.jsonl')
            ruta.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in lista), encoding='utf-8')


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    lector.add_argument('--procesos', type=int, choices=range(1, 23), default=1)
    args = lector.parse_args()
    guardar(generar(args.procesos), args.base, args.salida)
