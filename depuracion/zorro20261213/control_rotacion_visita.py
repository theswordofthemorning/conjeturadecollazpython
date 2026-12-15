"""Gatas y Ratón. Rotación de dos bloques y límite de tamaño en la primera fecha."""
from argparse import ArgumentParser
from fractions import Fraction
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_coste import recuperar
from control_escala_fase3 import ganancias
from control_franjas import arista
from control_reinicios import paso

SUBE = '1101101101011011010'
BAJA = '111010110101101101011011010'
SALIDA = '111011100'
COLA = '10110110110110110011101101101101101001101'
ALFA = Fraction(3**12, 2**19)
BETA = Fraction(3**17, 2**27)
TECHO = Fraction(17, 16)
CORTES = (880000, 888888, 888889, 896400, 896480, 896482, 896484, 896485,
          990000, 999900, 999999, 1000000)
SERIE = 'abc_rotacion_visita'


def inversas(x, tope):
    # Parejas de origen y peso por profundidad. Se conservan todas las ramas.
    nivel = [(x, 0)]
    yield nivel
    for _ in range(tope):
        nivel = [(2*u, p) for u, p in nivel] + [
            ((2*u-1)//3, p+1) for u, p in nivel if u % 3 == 2]
        yield nivel


def tramo(inicio, palabra, sin_visitas=False):
    z, c, t = inicio
    pendiente = Fraction(1)
    piso, techo = 0, 9
    for i, a in enumerate(map(int, palabra), 1):
        z, c = arista(z, c, a)
        assert z >= 0 and (c > 0 or (i == len(palabra) and z == 1 and c == 0))
        t = (3**a*t+a)*122 % 243
        pendiente *= Fraction(3**a, 2)
        g = 1
        if sin_visitas:
            g = Fraction(*ganancias(t)[2])
            assert g == max(Fraction(3**p, 2**j) for j, nivel in enumerate(inversas(t, 5))
                            for _, p in nivel)
        piso = max(piso, g/pendiente)
        techo = min(techo, Fraction(17, 6 if z == 0 else 2)/pendiente)
    print(palabra, (z, c, t), pendiente, piso, techo)
    return (z, c, t), pendiente, piso, techo


def comprobar_bloques():
    inicio = (0, 7, 118)
    marca = (0, 11, 209)
    print('Bloque, estado final, factor, extremo inferior y superior de entrada')
    assert tramo((1, 1, 0), SUBE) == (inicio, ALFA, 1/ALFA, TECHO/ALFA)
    assert tramo(inicio, SUBE, True) == (inicio, ALFA, 1, TECHO/ALFA)
    assert tramo(inicio, BAJA, True) == (inicio, BETA, 1/BETA, TECHO/BETA)
    assert tramo(inicio, SALIDA[:-1], True)[2:] == (1, Fraction(1088, 729))
    assert tramo(inicio, SALIDA) == (marca, Fraction(729, 512),
                                    Fraction(512, 729), Fraction(1088, 729))
    fin, _, piso, techo = tramo(marca, COLA)
    assert fin[:2] == (1, 0) and len(COLA) == 41
    assert (piso, techo) == (Fraction(262144, 177147), Fraction(146028888064, 94143178827))
    assert TECHO*BETA/ALFA < ALFA < 1/BETA == piso*512/729
    assert 1 < TECHO*BETA/ALFA and 1/BETA < TECHO/ALFA
    assert 1/BETA < Fraction(256, 243) < TECHO < min(techo*512/729, Fraction(1088, 729))
    for bloque in (SUBE, BAJA):
        assert recuperar(SUBE+bloque[:2]) == 1989627
        assert bloque.count('1') >= 5 and (bloque+SALIDA).count('1') >= 15
        t = 0
        for a in map(int, bloque+SALIDA):
            t = (3**a*t+a)*pow(2, -1, 3**15) % 3**15
        assert t == 7355576
    niveles = list(inversas(t, 15))
    print('Sitio módulo 3^15', t, 'pesos máximos por j', [max(p for _, p in v) for v in niveles])
    for j, nivel in enumerate(niveles):
        if j == 1:
            assert [u for u, p in nivel if p == 1] == [(2*t-1)//3]
        elif j == 4:
            assert [u for u, p in nivel if p == 3] == [(16*t-23)//27]
        limite = Fraction(3, 2) if j < 4 else Fraction(27, 16)
        assert max(Fraction(3**p, 2**j) for _, p in nivel) <= limite
        assert all(Fraction(3**p, 2**j) < limite for _, p in nivel) or j in (1, 4)


def rotacion(vueltas):
    # W = a / 2^d, sin evaluar logaritmos ni guardar potencias en SQLite.
    a, d = 1, 0
    for k in range(1, vueltas+1):
        if a*3**12*16 < 17 << (d+19):
            bloque = SUBE
        else:
            bloque = BAJA
        d += len(bloque)
        a *= 3**bloque.count('1')
        assert a*16 < 17 << d
        if a*3**17 > 1 << (d+27):
            uno = a*243*1000000 >> (d+8)
            cuatro = a*27*1000000 >> (d+5)
            yield k, bloque, (d+9, uno, cuatro)
        else:
            yield k, bloque, None


def fisica(palabra, fecha, uno, cuatro):
    # Testigo independiente con reloj físico, sin comparar pendientes en el recorrido.
    h = len(palabra)
    n = recuperar(palabra)+(1 << h)
    x, y = n, n+1
    p = q = 0
    for i, a in enumerate(palabra):
        assert x != y
        assert n <= x and 2*max(x, y) <= 17*n and x % 2 == int(a)
        if i < fecha:
            assert all(u >= n for nivel in inversas(x, min(i, 5)) for u, _ in nivel)
        if i == fecha-12:
            anterior = y
        if i == fecha:
            assert x % 3**15 == 7355576 and q == p+1 and y == 3*x+11
            niveles = list(inversas(x, 15))
            for j in range(1, 16):
                u = min(u for nivel in niveles[:j+1] for u, _ in nivel)
                if j <= 3:
                    assert 3*u == 2*x-1 and (u < n) == (uno < 1000000)
                    assert 1000000*u//n == uno
                else:
                    assert 27*u == 16*x-23 and 512*u+924 == 54*anterior
                    assert 512*u+951 <= 459*n and 1000000*u//n == cuatro
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
    assert n <= x == y and 2*x <= 17*n and p == q and fecha+41 == h
    print('Testigo i, H, peso final, millonésimas de u/n a uno y cuatro', fecha, h, p, uno, cuatro)



def por_intervalos(vueltas, comprobadas):
    # Redondeo hacia afuera en una unidad de 2^-96 en cada multiplicación.
    # Un solapamiento con cualquier frontera hace fallar la verificación.
    escala = 1 << 96
    l = h = escala
    p = d = 0
    sube, baja = 3**12, 3**17
    for k in range(1, vueltas+1):
        if 16*h*sube < 17*escala << 19:
            a, j, peso = sube, 19, 12
        else:
            assert 16*l*sube > 17*escala << 19
            a, j, peso = baja, 27, 17
        l, h = l*a >> j, -((-h*a) >> j)
        p, d = p+peso, d+j
        if h*baja < escala << 27:
            if k <= len(comprobadas):
                assert comprobadas[k-1] is None
            continue
        assert l*baja > escala << 27
        u = l*243*1000000//(256*escala)
        v = l*27*1000000//(32*escala)
        assert u == h*243*1000000//(256*escala)
        assert v == h*27*1000000//(32*escala)
        if k <= len(comprobadas):
            assert comprobadas[k-1] == (d+9, u, v)
        if v >= 896484:
            # Nuevo cotejo sin intervalos, sólo en el primer contraejemplo.
            assert 3**p*27*1000000 >> (d+5) == 896484
            print('Primer fallo a 896484, vuelta, i, H, peso en i', k, d+9, d+50, p+6)
            return k
    return None


def prefijo(estado, palabra):
    # r es el menor origen del prefijo, x su sitio actual y a el salto
    # al añadir 2^d al origen. Cada salida parte de una copia de estos datos.
    r, x, a, d = estado
    for bit in map(int, palabra):
        if (x & 1) != bit:
            r += 1 << d
            x += a
        if bit:
            a *= 3
            x = 3*x+1
        x >>= 1
        d += 1
    return r, x, a, d


def cotejar_afines(comprobadas):
    estado = (0, 0, 1, 0)
    salidas = 0
    for k, sitio in enumerate(comprobadas, 1):
        # Se vuelve a calcular el bloque a partir de la pendiente del prefijo.
        # El segundo control usa los bits levantados para probar t=0.
        _, _, a, d = estado
        bloque = SUBE if 16*531441*a < 17 << (d+19) else BAJA
        estado = prefijo(estado, bloque)
        r, x, a, i = prefijo(estado, SALIDA)
        if 512*a*3**17 <= 729 << (i+27):
            assert sitio is None
            continue
        assert sitio and sitio[0] == i and x % 3**15 == 7355576
        assert 0 < r < 1 << i and 25000*i < r
        if i > 72:
            assert max(6000000000000000000, 1000000*i) <= r
        if k <= 256:
            # Cotejo independiente sobre el representante t=0.
            assert r == recuperar(''.join(w for _, w, _ in rotacion(k))+SALIDA)
            y = r
            for _ in range(i):
                y = paso(y)
            assert y == x
        for j, den, constante, entero in [(1, 3, 1, sitio[1]), (4, 27, 23, sitio[2])]:
            m, resto = divmod((x << j)-constante, den)
            b, residuo = divmod(a << j, den)
            assert resto == residuo == 0 and min(m, b) > 0
            # Si hay una diferencia de una millonésima la comprobación falla.
            assert entero*r <= 1000000*m < (entero+1)*r
            assert 1000000*b >> i == entero
            if j == 4:
                assert 512*b < 459 << i and 1000000*m < 896485*r
        salidas += 1
    print('Salidas con las mismas millonésimas en t=0 y en la pendiente, a uno y a cuatro', salidas)

def tablas(indices, salida):
    filas, sitios, palabras = [], [], []
    comprobadas = []
    for k, bloque, sitio in rotacion(max(indices)):
        comprobadas.append(sitio)
        if k <= 1173:
            palabras.append(bloque)
        if sitio is not None:
            sitios.append(sitio)
        if k in (116, 166, 1173):
            assert sitio is not None
            fisica(''.join(palabras)+SALIDA+COLA, *sitio)
        if k not in indices:
            continue
        fechas = [i for i, _, _ in sitios]
        assert sitios and min(fechas) == 66 and len(set(fechas)) == len(fechas)
        print('Vueltas, salidas, última fecha', k, len(sitios), fechas[-1])
        print('Q, fórmula, unión, quedan, primer hueco')
        for q in CORTES:
            codigos = [int(u < q)+2*int(v < q) for _, u, v in sitios]
            assert 1 not in codigos
            fila = punto(SERIE, k, q, fechas, codigos)
            filas.append(fila)
            fallos = fila['ninguna']
            print(q, len(fila['ambas']), len(sitios)-len(fallos),
                  len(fallos), fallos[0] if fallos else '-')
        print('Mayor fracción a uno entre visitas y a cuatro, fecha')
        print(max((u, i) for i, u, _ in sitios if u < 1000000), max((v, i) for i, _, v in sitios))
    cotejar_afines(comprobadas)
    assert por_intervalos(87345, comprobadas) == 87345
    if salida:
        salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                          encoding='utf-8')


def referencia(base):
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        t, f, c = db.execute("""SELECT total,formula,copa FROM fase3variaciones
            WHERE serie='abc_tamano_cuatro' AND fecha='2026-12-14'
            AND indice=256 AND plazo=10000""").fetchone()
    assert t == c and 0 < f < t
    print('Otra población, clases H≤256 en SQLite, total, uno, cuatro sin uno', t, f, c-f)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--base', type=Path, default=Path(__file__).resolve().parents[2]/'afirmaciones.db')
    parser.add_argument('--indices', type=int, nargs='+', default=[256, 4096, 16384])
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    if min(args.indices) < 3:
        parser.error('Se necesitan al menos tres vueltas.')
    referencia(args.base)
    comprobar_bloques()
    tablas(args.indices, args.salida)
