"""Plazo de uno con posiciones reservadas o con correcciones del patrón."""
from argparse import ArgumentParser
from collections import Counter
import json
from math import comb
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_patron_uno import (ALTO, BAJO, EXTRAS, MAXIMO, MEDIO, buscar, cortes, fechas,
                                plazo, ultimas)

AQUI = Path(__file__).resolve().parent
INDICES = (125, 128, 139, 141, 150, 160, 168, 171, 177, 182, 187, 193, 206)
TOPES = (512, 1100, 4096, 8192)
VENTANAS = (0, 8, 10, 21, 24, 32, 35, 40, 45, 52, 53, 99, 156, 240, 267,
            286, 305, 324, 332, 350, 351)
MITADES = (0, 2, 3, 4, 5, 6, 7, 8, 10, 12, 16, 20, 24, 28, 30, 31, 32, 33, 34)
NUNCA = 99999


def umbrales(fila, extra):
    salida = []
    for inicio in (0, 3):
        v = [99 if x is None else x for x in fila[inicio:inicio+3]]
        assert v[0] >= v[1] >= v[2]
        salida.append(next((j for j in range(3) if v[j] <= extra), 3))
    a, b = salida
    assert (a, b) in ((0, 0), (1, 0), (1, 1), (2, 1), (3, 1), (3, 2))
    return a, b


def cadenas(bajas):
    # Longitud del tramo conectado que termina en cada candidata.
    longitud = []
    for baja in bajas:
        longitud.append(longitud[-1]+1 if longitud and baja else 1)
    assert max(longitud) <= 3
    return longitud


def reglas(longitud, a, b):
    # Se retiran las últimas b posiciones. Si a es finito y a=b+1 se añade un 1 auxiliar.
    m = len(longitud)
    n = m-b
    cola = ((1 << b)-1) << n
    if a == b:
        return [cola], []
    directas, otras = [], []
    for j in range(n+int(a < 3 and a == b+1)):
        k = longitud[j] if j < n else longitud[n-1]+1
        for l in range(j-k+1, j):
            mascara = cola | (1 << l)
            if j < n:
                mascara |= 1 << j
            (directas if j == l+1 else otras).append(mascara)
    return directas, otras


def distancias(x, longitud, a, b):
    n = len(longitud)-b
    coste = (x >> n).bit_count()
    if a == b:
        return coste, coste
    precios = [((x >> (j-1)) & 1)+1-((x >> j) & 1)
               for j in range(1, n) if longitud[j] >= 2]
    if a < 3 and a == b+1:
        precios.append((x >> (n-1)) & 1)
    return coste+precios[-1], coste+min(precios)


def por_mascara(i, longitud, fila, puntos):
    m = len(longitud)
    xs = list(range(1 << m))
    for extra in EXTRAS:
        cerca, lejos = reglas(longitud, *umbrales(fila, extra))
        codigos = [int(any(x & v == v for v in cerca))+2*int(any(x & v == v for v in lejos))
                   for x in xs]
        puntos.append(punto('abc_sitios_uno', i, extra, xs, codigos))
    costes = [distancias(x, longitud, *umbrales(fila, 0)) for x in xs]
    print('Cambios', i, 'N', len(xs), 'distancia mínima', sorted(Counter(y for x, y in costes).items()))
    for k in range(5):
        codigos = [int(f <= k)+2*int(c <= k) for f, c in costes]
        puntos.append(punto('abc_distancia_uno', i, k, xs, codigos))


def contar(longitud):
    # Coeficientes de los fallos al reservar k posiciones de las n disponibles.
    # Si se reserva la última, deben quedar libres las anteriores en conflicto.
    def serie(completa):
        filas = [[1]+[0]*34]
        for n, t in enumerate(longitud, 1):
            d = t if completa else min(2, t)
            filas.append([1]+[filas[n-1][j]+filas[n-d][j-1] for j in range(1, 35)])
        return filas
    return serie(False), serie(True)


def mitad(n, cantidades):
    return next(k for k in range(min(n, 34)+1) if 2*cantidades[k] <= comb(n, k))


def estudiar(datos, tabla, resumen, puntos):
    reloj = [k for k, (_, s) in datos.items() if k > 85 and MEDIO < s < ALTO]
    longitud = cadenas([datos[k][1] < BAJO for k in reloj])
    assert all((longitud[j] == 3) == (datos[k][1] < MAXIMO) for j, k in enumerate(reloj))
    assert [k for k, t in zip(reloj, longitud) if t == 3][0] == 169
    directa, completa = contar(longitud)
    costes, ventanas, mitades = {}, {}, {}
    m = 0
    for i, (p, s) in datos.items():
        if m < len(reloj) and reloj[m] == i:
            m += 1
        if i < 123 or s >= MEDIO:
            continue
        fila = buscar(tabla, s)
        a, b = umbrales(fila, 0)
        if i in INDICES:
            por_mascara(i, longitud[:m], fila, puntos)
        n = m-b
        if a == 3:
            mitades[i] = mitad(n, directa[n]), mitad(n, completa[n])
            assert mitades[i][1] <= mitades[i][0]
            j = next((j for j in reversed(range(n)) if longitud[j] == 3), None)
        else:
            j = None
        fijas = b+2 if a == 3 else a
        leer = b+1 if j is not None else NUNCA
        costes[i] = fijas, leer
        distancia = buscar(resumen, s)[1]
        directas, otras = reglas(longitud[:m], a, b)
        assert min(x.bit_count() for x in directas+otras) == fijas
        assert min(i-reloj[(x & -x).bit_length()-1] for x in directas+otras) == distancia
        if i >= 188:
            corto = distancia if fijas <= 3 else NUNCA
            largo = i-reloj[j-2] if j is not None else NUNCA
            ventanas[i] = corto, largo
            assert min(corto, largo) <= 351
        if i in (141, 187, 206, 439, 4804, 8190):
            print('Fecha', i, 'peso', p, 'D', plazo(s), 'm', m, 'umbrales', a, b,
                  'triple', reloj[j-2:j+1] if j is not None else [], 'cola', reloj[n:m])
        if i in (206, 439, 4804):
            print('Medianas', i, n, mitades[i], 'fallos directos, completos, N',
                  [(k, directa[n][k], completa[n][k], comb(n, k)) for k in sorted(set(mitades[i]))])
    assert [i for i, t in costes.items() if min(t) == 4] == [141, 160, 168, 187]
    assert next(i for i, t in ventanas.items() if min(t) == 351) == 4804
    print('En el extremo', [i for i, t in ventanas.items() if min(t) == 351])
    print('Reservas fijas y cambios', sorted(Counter((f, min(f, l)) for f, l in costes.values()).items()))
    print('Reducción de la mediana', sorted(Counter(f-c for f, c in mitades.values()).items()))
    for indice in TOPES:
        for serie, datos_serie, cortes_serie in (
                ('editar_uno', costes, range(5)), ('ventana_uno', ventanas, VENTANAS),
                ('mitad_uno', mitades, MITADES)):
            xs = [i for i in datos_serie if i <= indice]
            for k in cortes_serie:
                codigos = [int(datos_serie[i][0] <= k)+2*int(datos_serie[i][1] <= k) for i in xs]
                puntos.append(punto('abc_'+serie, indice, k, xs, codigos))
    return costes, ventanas, mitades


def contraste(db, datos, resumen, costes, puntos):
    # Volver a los votos de la reserva consecutiva y a las máscaras completas.
    votos = 0
    for serie, columna in [('reserva_uno', 0), ('anticipacion_uno', 1)]:
        sql = '''SELECT resto, plazo, formula+copa>0 FROM fase3clases
                 WHERE serie=? AND indice=8192'''
        limites = {i: buscar(resumen, datos[i][1])[columna] for i in costes}
        for r, k, hay in db.execute(sql, ('abc_'+serie,)):
            assert (limites[int(r)] <= k) == hay
            votos += 1
    assert votos == 2978*(7+14)
    print('Votos por fecha recuperados de SQLite', votos)
    cuenta = 0
    for f in puntos.copy():
        if f['serie'] != 'abc_sitios_uno':
            continue
        i, d, total = f['indice'], f['plazo'], f['total']
        if i not in (125, 128, 141, 150, 160, 168, 193, 206):
            continue
        sql = '''SELECT resto, formula+copa>0 FROM fase3clases
                 WHERE serie='abc_patron_uno' AND indice=? AND plazo=?'''
        previos = {int(x): bool(y) for x, y in db.execute(sql, (i, d))}
        xs = list(range(total))
        assert len(previos) == total
        ganan = set(f['formula']+f['ambas']+f['copa'])
        assert sum(previos.values()) == len(ganan)
        for orden in (range(f['bits']), reversed(range(f['bits']))):
            # Colocar la respuesta favorable en la máscara con la cifra a uno.
            v = [previos[x] for x in xs]
            for j in orden:
                s = 1 << j
                for x in xs:
                    if not x & s:
                        v[x], v[x+s] = v[x] and v[x+s], v[x] or v[x+s]
            assert ganan == {x for x in xs if v[x]}
        puntos.append(punto('abc_patron_reserva', i, d, xs,
                            [int(previos[x])+2*int(x in ganan) for x in xs]))
        cuenta += total
    assert cuenta == 99840
    print('Votos de patrones cotejados con las reservas en dos órdenes', cuenta)


def ejecutar(base):
    tabla = cortes()
    resumen = ultimas(tabla)
    puntos = []
    datos = {i: (p, s) for i, p, s in fechas(max(TOPES))}
    costes, ventanas, mitades = estudiar(datos, tabla, resumen, puntos)
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        contraste(db, datos, resumen, costes, puntos)
    for serie in sorted({t['serie'] for t in puntos}):
        filas = [t for t in puntos if t['serie'] == serie]
        print(serie, len(filas), sum(t['total'] for t in filas))
    print('Puntos, votos', len(puntos), sum(t['total'] for t in puntos))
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
