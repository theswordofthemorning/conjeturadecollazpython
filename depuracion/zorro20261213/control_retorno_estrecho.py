"""Transferencia por ventanas cuyos comienzos vuelven a una franja estrecha."""
from argparse import ArgumentParser
import hashlib
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_cupo_resto import log_mas_uno
from control_reloj_cuatro import avanzar, firmas

AQUI = Path(__file__).resolve().parent
BITS = 65536
FINA = 22000
MENOR, MAYOR = 125743, 126797
CORTO = 25781
MALLAS = (256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096, 8192, 12000, 16000, FINA)
TASAS = {1: 23735, 4: 10485}
CARGAS = {1: 16, 4: 20}


def separacion(bits):
    # Residuos dirigidos de los vecinos de log(2)/log(3). La distancia
    # positiva del vecino inferior se acota por debajo en unidades enteras.
    unidad = 1 << (2*bits+64)
    limite = 1 << bits
    l, h = log_mas_uno(1, unidad)
    x, y = log_mas_uno(2, unidad)
    b = d = 1
    lotes = pasos = 0
    maximo = 0
    while True:
        assert 0 < l <= h and 0 < x <= y and max(b, d) <= limite
        # d*l >= 2^(bits_d+bits_l-2). Basta una cota de G por 2^26 d.
        maximo = max(maximo, 2*bits+66-d.bit_length()-l.bit_length())
        if b+d > limite:
            break
        if l > y:
            n = min((l-1)//y, (limite-d)//b)
            l, h, d = l-n*y, h-n*x, d+n*b
        else:
            assert x > h
            n = min((x-1)//h, (limite-b)//d)
            x, y, b = x-n*h, y-n*l, b+n*d
        assert n > 0
        lotes += 1
        pasos += n
    assert maximo < 26
    print('Separación, bits, lotes, mediantes, cargo en bits', bits, lotes, pasos, maximo)


def retornos():
    # Los saltos de muestreo más cortos que encierran ambos sentidos.
    assert (1 << MAYOR) < 3**80000 and 3**79335 < 1 << MENOR
    assert FINA*3**665 < (FINA+1) << 1054
    pendientes = list(MALLAS)
    opciones = {}
    a = 0
    w = 1
    u = v = None
    for j in range(1, CORTO+1):
        if w < 1 << j:
            w *= 3
            a += 1
        if u is None or w << u[0] < u[2] << j:
            u = j, a, w
        elif v is not None and w << v[0] <= v[2] << j:
            continue
        if v is None or w << v[0] > v[2] << j:
            v = j, a-1, w
        while pendientes:
            m = pendientes[0]
            if (3*m*u[2]) << v[0] >= ((m+1)*v[2]) << u[0]:
                break
            opciones[m] = max(u[0], v[0])
            assert (36, 109) == tuple(16*k*3**14//(1 << 21) for k in (1, 3))
            assert (36, 109) == tuple(16*k*3**14*(m+1)//(m << 21) for k in (1, 3))
            print('Malla, subida, peso, bajada, peso', m, *u[:2], *v[:2])
            pendientes.pop(0)
        if not pendientes:
            break
    assert opciones[FINA] == CORTO
    return opciones


def capas(m, hasta):
    # e es el menor exponente cuyo extremo superior supera el piso.
    # Al avanzar puede quedarse como está o aumentar en uno.
    a = 3**14*m
    b = 3**14*(m+1)
    c = (1 << 21)*m
    for j in range(hasta+1):
        d = 999999*c
        assert d < 1000000*b <= 3*d and 18*a > 17*c
        alto = 2000000*b > 3*d
        doble = 6*a < 17*c
        sube = 1000000*b <= 2*d
        yield alto, doble, sube
        c *= 2
        if sube:
            a *= 3
            b *= 3


def diagrama(j):
    estados = sorted(firmas('Una' if j == 1 else 'MarcaCuatro'))
    ancho = len(estados)
    assert ancho == (190 if j == 1 else 102)
    ids = {k: i for i, k in enumerate(estados)}
    arcos = {}
    for alto in (0, 1):
        for doble in (0, 1):
            for sube in (0, 1):
                lineas = []
                for e in (0, 1):
                    for i, k in enumerate(estados):
                        if not e and k[2] % 3 == 2 and not alto:
                            continue
                        if e and k[0] == 0 or not doble and (e or k[0] == 0):
                            continue
                        hijos = []
                        for a in (0, 1):
                            u = avanzar(k, a)
                            if u in ids and 0 <= e+a-sube <= 1:
                                hijos.append(ids[u]+(e+a-sube)*ancho)
                        lineas.append((i+e*ancho, hijos))
                arcos[alto, doble, sube] = lineas
    return 2*ancho, arcos


def contar(j, filtros):
    n, arcos = diagrama(j)
    actual = [1]*n
    for f in filtros:
        sig = [0]*n
        total = 0
        for k, hijos in arcos[f]:
            if x := actual[k]:
                total += x
                for u in hijos:
                    sig[u] += x
        yield total
        actual = sig


def estudiar(j, m, filtros, salto):
    huella = hashlib.sha256()
    coste, corto, largo = [], [], []
    tasa = TASAS[j]
    for l, n in enumerate(contar(j, filtros)):
        b = n.bit_length()
        huella.update(b.to_bytes(2, 'big'))
        huella.update(n.to_bytes((b+7)//8, 'big'))
        coste.append(b-l*tasa//100000)
        corto.append((salto*n+l+21).bit_length())
        largo.append((MAYOR*n+l+21).bit_length())
        if m == FINA and l in (0, 512, 1879, 3480, 4096, 8192, MENOR, MAYOR):
            print('Reloj, largo, cifras del cupo, margen, dos costes',
                  j, l, b, -coste[-1], corto[-1], largo[-1])
    if m == FINA:
        assert max(coste) <= CARGAS[j] and max(coste[MENOR], coste[MAYOR]) <= -1
        print('Cargo máximo y primera longitud', j, max(coste), coste.index(max(coste)))
    print('Huella', j, m, len(filtros), huella.hexdigest())
    return corto, largo


AMPLIAR = (4096, 8192, 16384, 32768, 49152, 61440, 65000, 65535, 65536)
OBJETIVOS = (8500, 8000, 6500, 5250, 5000, 4250, 4239, 4238, 4000,
             3500, 3211, 3210, 3000, 2556, 2555)


def longitud_tope(t):
    # Mayor L para la que el exponente con cargo de 32 cabe en t.
    return ((t-31)*100000-1)//TASAS[1]


def poblacion():
    # Rejilla de longitudes con ambos lados de cada cambio entero.
    xs = set(range(512, 276001, 128))
    for t in AMPLIAR:
        for borde in (32*t//9, longitud_tope(t)):
            xs.update((borde, borde+1))
    return sorted(xs)


def tablas(coleccion):
    puntos = []
    for j, umbral in ((1, 2420), (4, 1100)):
        xs = list(range(4096, 8192))
        previo = set()
        for m in MALLAS:
            corto, largo = coleccion[j, m]
            codigos = [int(largo[l]*10000 <= umbral*l)+2*int(corto[l]*10000 <= umbral*l)
                       for l in xs]
            assert 1 not in codigos
            cubiertos = {l for l, c in zip(xs, codigos) if c}
            print('Malla', j, m, 'F, unión, pendientes, entran, salen',
                  codigos.count(3), len(cubiertos), len(xs)-len(cubiertos),
                  len(cubiertos-previo), len(previo-cubiertos))
            previo = cubiertos
            puntos.append(punto('abc_malla_'+('uno' if j == 1 else 'cuatro'), umbral, m, xs, codigos))
    xs = poblacion()
    for t in AMPLIAR:
        codigos = [int(9*l <= 32*t)+2*int(TASAS[1]*l//100000+32 <= t) for l in xs]
        print('Bits de la separación', t, 'topes', 32*t//9, longitud_tope(t))
        assert 1 not in codigos
        puntos.append(punto('abc_alcance_retorno', BITS, t, xs, codigos))
    # Exigencia en milésimas. El corte es la relajación respecto de 8,500.
    xs = list(range(1001))
    for objetivo in OBJETIVOS:
        codigos = [int(9*objetivo <= 23000 or 4*(objetivo+1000) <= 25*x)
                   + 2*int(19*objetivo <= 61000 or 21*(objetivo+1000) <= 200*x)
                   for x in xs]
        assert 1 not in codigos
        puntos.append(punto('abc_brecha_retorno', 8500, 8500-objetivo, xs, codigos))
    return puntos


def contraste(base):
    # Las 512 longitudes de la tabla anterior certifican el punto de partida.
    pesos = {}
    for linea in (AQUI/'cupos_resto.txt').read_text(encoding='utf-8').splitlines()[1:]:
        l, _, _, u, v = linea.split()
        l = int(l)
        if 512 <= l <= 1023:
            a, b = int(u)+l+22, int(v)+l+22
            assert a**32 <= 1 << (9*l) and b**25 <= 1 << (4*l)
            pesos[l] = tuple(((x**1000-1).bit_length()+l-1)//l for x in (a, b))
    assert len(pesos) == 512
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        sql = '''SELECT resto,plazo,formula,copa FROM fase3clases
                 WHERE serie='abc_exponente_ventana' AND indice=1023'''
        votos = 0
        for r, t, a, b in db.execute(sql):
            u, v = pesos[int(r)]
            assert (a, b) == (u <= t, v <= t)
            votos += 1
    assert votos == 512*32
    print('Votos anteriores contrastados', votos)


def ejecutar(base):
    contraste(base)
    separacion(BITS)
    saltos = retornos()
    coleccion = {}
    for m in MALLAS:
        filtros = list(capas(m, MAYOR if m == FINA else 8191))
        for j in (1, 4):
            coleccion[j, m] = estudiar(j, m, filtros, saltos[m])
    puntos = tablas(coleccion)
    for s in sorted({f['serie'] for f in puntos}):
        datos = [f for f in puntos if f['serie'] == s]
        print(s, len(datos), sum(f['total'] for f in datos))
    print('Puntos, votos', len(puntos), sum(f['total'] for f in puntos))
    return puntos


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    args = lector.parse_args()
    filas = ejecutar(args.base)
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                               encoding='utf-8')
