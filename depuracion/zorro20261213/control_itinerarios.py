"""Fase de cada corte y coste de la longitud que resta antes de la visita de uno."""
from argparse import ArgumentParser
import base64
import hashlib
import json
import zlib
from pathlib import Path
import sqlite3

from control_bandas_fase3 import FECHA, punto
from control_ventanas_interiores import avanzar, capas, diagrama, entradas, filtrar, perfil, recuento

AQUI = Path(__file__).resolve().parent
C, D = 125743, 126797
INICIO, FIN = 276214, 521817
ESCALA = 1 << 32
PASOS = (103, 128)


def techo(l):
    return l*23715//100000


def despues():
    # [1+1/31000,1+1/22000). Deshacer el factor común 1000.
    a, b = 3**14*31001*22, 3**14*22001*31
    c = (1 << 21)*31000*22
    for _ in range(C+1):
        d = 999999*c
        assert d < 1000000*b <= 3*d and 18*a > 17*c
        sube = 1000000*b <= 2*d
        yield 2000000*b > 3*d, 6*a < 17*c, sube
        c *= 2
        if sube:
            a *= 3
            b *= 3


def adicional(antes):
    n, arcos = diagrama(1)
    inicio = list(entradas(n, arcos))[-1]
    fs = list(capas(67000, C) if antes else despues())
    prefijo = list(capas(22000, 128))
    assert prefijo == fs[:129]
    assert sum(f[2] for f in fs[:-1]) == 79335 and fs[-1][:2] == (True, True)
    v = inicio
    for f in fs[:-1]:
        v = avanzar(arcos[f], v)
    h = hashlib.sha256()
    valores = list(perfil(arcos, prefijo, inicio, filtrar(arcos[fs[-1]], v), h))
    return [valores[k] for k in PASOS], h.hexdigest()


def potencias():
    # Tabla exacta floor(2^(v/2500) * 2^32). Encerrar la raíz y
    # multiplicar hacia fuera en 80 bits. No se calculan logaritmos.
    m = 1 << 80
    a, b = m, 2*m
    while b-a > 1:
        q = (a+b)//2
        if q**2500 <= 1 << 200001:
            a = q
        else:
            b = q
    x = y = m
    tabla = []
    for _ in range(2500):
        assert x >> 48 == y >> 48
        tabla.append(x >> 48)
        x, y = x*a >> 80, (y*b+m-1) >> 80
    return tabla


def normalizar(par, e):
    a, b = par
    return ((a << 32)-1)//(b << e)+1


def dividir(valor, bits):
    assert bits in (32, 33)
    resultado = valor >> bits
    assert resultado << bits == valor
    return resultado


def camino(k, bases, coef):
    # Se usan cuatro cortes como máximo. El denominador común 2^164
    # contiene cinco factores 2^32 y hasta cuatro saltos de un bit.
    x, y, p, q = coef
    n = D+k
    iniciales = [b << 132 for b in bases[:n]]
    libres, separados, uno, simples, posteriores = [iniciales.copy() for _ in range(5)]
    marcados = [0]*n
    for l in range(n, FIN-7):
        a, b = l-C, l-D
        r = 32+techo(l)-29819-techo(a)
        s = 32+techo(l)-30069-techo(b)
        if b >= n:
            t = 32+techo(b)-29819-techo(b-C)
            sin_largo_inicial = dividir(x*separados[b-C], t)
        else:
            sin_largo_inicial = separados[b]
        libres.append(dividir(x*libres[a], r)+dividir(y*libres[b], s))
        separados.append(dividir(x*separados[a], r)+dividir(y*sin_largo_inicial, s))
        uno.append(dividir(x*uno[a], r)+dividir(y*simples[b], s))
        simples.append(dividir(x*simples[a], r))
        posteriores.append(dividir(q*posteriores[a], r))
        marcados.append(dividir(p*marcados[a], r)+dividir(y*posteriores[b], s))
    for l in range(INICIO-8, FIN-7):
        u = libres[l], separados[l], uno[l], simples[l]+marcados[l]
        assert u[0] >= u[1] >= u[2] >= u[3] > 0
        yield u


def cubre(v, e, meta, tabla):
    # v representa la cota K con factor 2^(e-164).
    a, b = divmod(meta, 2500)
    return v <= tabla[b] << (132+a-e)


def analizar(k, bases, coef, tabla, fina):
    variantes = (2, 3, 4) if fina else (1,)
    abiertos = {(t, j): bytearray() for t in variantes for j in range(4)}
    for l, cantidades in enumerate(camino(k, bases, coef), INICIO):
        e = techo(l-8)
        assert e >= 185 and l+51576 < 2**21
        for j, n in enumerate(cantidades):
            v = 25781*n+1
            sep = e <= 65536 and v <= 1 << (65536+164-e)
            if fina and k == 128 and j == 3:
                assert cubre(v, e, 237227*l//400, tabla)
                if l == 280697:
                    assert not cubre(v, e, 237226*l//400+1, tabla)
            piso = v <= 1 << (164+593*l//2500-e)
            abiertos[variantes[0], j].append(int(not (sep or piso)))
            if fina:
                abiertos[3, j].append(int(not (sep or cubre(v, e, 593*l, tabla))))
                abiertos[4, j].append(int(not (sep or cubre(v, e, 593*l+100, tabla))))
    return abiertos


EXTREMO = 752344
CORTES = (276214, 379573, 379575, 380000, 381000, 382000, 383000, 384000, 385000,
          386000, 387000, 388000, 389000, 389112, 389113, 389114, 390167, 390168, 521817, 521818)


def datos_base():
    finos = []

    def recoger(l, valor):
        finos.append(((valor*ESCALA-1) >> techo(l))+1)

    return finos, recuento(1, recoger)


def reunir(tarea):
    return datos_base() if tarea == 0 else adicional(tarea == 1)


def dimensiones(datos, antes, despues):
    finos, (_, costes, formas, base, huella) = datos
    assert f'Huellas 1 {base} {huella}' in (AQUI/'evidencia_ventanas_interiores.txt').read_text()
    assert len(finos) == len(costes[1]) == 126926
    print('Sumas, enlaces, antes y después', base, huella, antes[1], despues[1])
    enteras = [ESCALA << b for b in costes[1]]
    tabla = potencias()
    assert 2304**593 > 2049**593 << 100
    assert 67001*3**(4*79335) > 67000 << (4*C)
    assert 31000*3**(80000+2*79335) > 31001 << (D+2*C)
    assert 3**(80000+3*79335) > 1 << (D+3*C)
    assert 5*C > FIN-8 and 23715*C//100000 == 29819 and 23715*D//100000 == 30069
    inicial = bytearray(techo(l-8)+28 > max(65536, 593*l//2500) for l in range(INICIO, FIN+1))
    assert sum(inicial) == 235810
    resultados = {}
    for i, k in enumerate(PASOS):
        a, b = formas[k][0], formas[k][2]
        c, d = antes[0][i], despues[0][i]
        coef = [normalizar(p, 30069 if j == 1 else 29819) for j, p in enumerate((a, b, c, d))]
        print('Factores', k, *coef)
        filas = {(0, j): inicial for j in range(4)}
        filas.update(analizar(k, enteras, coef, tabla, False))
        filas.update(analizar(k, finos, coef, tabla, True))
        for (t, j), v in sorted(filas.items()):
            if t:
                assert not any(x and not y for x, y in zip(v, filas[t-1, j]))
            print('Abiertos', k, t, j, sum(v), INICIO+v.index(1), INICIO+v.rindex(1))
        resultados[k] = filas
    return resultados


def bloque(nombre, indice, t, a, b):
    # a y b valen uno si queda pregunta. Se guardan los dos aciertos.
    n = EXTREMO-INICIO+1
    datos = bytes(3-x-2*y for x, y in zip(a, b))+bytes([3])*(EXTREMO-FIN)
    assert len(datos) == n
    f, c, h = [datos.count(x) for x in range(1, 4)]
    print('Longitudes', nombre, indice, t, f+h, c+h, n-datos.count(0), datos.count(0), f, c)
    return dict(serie='abc_'+nombre+'_itinerario', fecha=FECHA, indice=indice, plazo=t,
                primero=INICIO, total=n, sha256=hashlib.sha256(datos).hexdigest(),
                datos=base64.b64encode(zlib.compress(datos, 9)).decode('ascii'))


def extremos(abiertos):
    ultimos = [0]*2500
    for l, voto in enumerate(abiertos, INICIO):
        if voto:
            ultimos[l % 2500] = l
    return ultimos


def lotes(resultados, db):
    bloques, puntos = [], []
    for t in range(5):
        for k in PASOS:
            filas = resultados[k]
            bloques.append(bloque('cola', k, t, filas[t, 0], filas[t, 1]))
            bloques.append(bloque('fase', k, t, filas[t, 2], filas[t, 3]))
        a, b = resultados[103][t, 3], resultados[128][t, 3]
        perdidas = [i for i, (x, y) in enumerate(zip(a, b), INICIO) if not x and y]
        print('Pérdidas al ampliar', t, perdidas)
        bloques.append(bloque('pasos', 2372, t, a, b))
    previos = extremos(resultados[103][0, 0])
    sql = """SELECT plazo,resto,copa FROM fase3clases WHERE serie='abc_tramo_interior' AND indice=2372"""
    votos = list(db.execute(sql))
    assert len(votos) == 47500
    assert all((previos[int(x)] < t) == c for t, x, c in votos)
    print('Votos anteriores', len(votos))
    xs = list(range(2500))
    for k in PASOS:
        ultimos = extremos(resultados[k][4, 3])
        for corte in CORTES:
            ys = [int(a < corte)+2*(b < corte) for a, b in zip(previos, ultimos)]
            puntos.append(punto('abc_resto_itinerario', k, corte, xs, ys))
            print('Restos', k, corte, ys.count(3), 2500-ys.count(0), ys.count(0))
    print('Puntos, cruces, votos de longitud y de resto', len(bloques)+len(puntos),
          len(bloques)+len(puntos)-7, sum(x['total'] for x in bloques), sum(x['total'] for x in puntos))
    return bloques, puntos


def guardar(datos, base, salida):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        bloques, puntos = lotes(dimensiones(*datos), db)
    if salida:
        for nombre, lista in [('longitudes', bloques), ('restos', puntos)]:
            ruta = salida/(nombre+'_itinerarios_20261214.jsonl')
            ruta.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in lista), encoding='utf-8')


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    lector.add_argument('--procesos', type=int, choices=(1, 2, 3), default=1)
    args = lector.parse_args()
    if args.procesos == 1:
        datos = list(map(reunir, range(3)))
    else:
        from multiprocessing import Pool
        with Pool(args.procesos) as grupo:
            datos = grupo.map(reunir, range(3))
    guardar(datos, args.base, args.salida)
