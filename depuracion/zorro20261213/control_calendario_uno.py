"""Gatas y Ratón. Calendario de uno, plazo de fusión y precisión para transferir."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
import json
import re
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_coste import recuperar
from control_franjas import arista
from control_reinicios import paso
from control_rotacion_visita import ALFA, BAJA, BETA, COLA, SALIDA, SUBE, TECHO

AQUI = Path(__file__).resolve().parent
PISO = TECHO*BETA/ALFA
PLAZOS = (4, 22, 23, 25, 28, 31, 33, 36, 39, 41, 42, 44, 45, 46, 47)
BITS = (0, 2, 4, 6, 7, 8, 9, 10, 11, 12, 16, 21, 84, 94, 98, 100, 102, 104, 108, 112, 128, 160)


def intervalo(palabra, cierre):
    # Pendiente al entrar en la ruta. El reloj del sitio es el final de palabra.
    z, c, t = 0, 7, 1
    l, h = PISO, TECHO
    w = Fraction(1)
    for j, a in enumerate(map(int, palabra+cierre), 1):
        z, c = arista(z, c, a)
        assert 0 <= z <= 4
        assert c > 0 or (j == len(palabra+cierre) and (z, c) == (1, 0))
        t = (3**a*t+a)*2 % 3
        w = w*3**a/2
        l = max(l, 1/w)
        h = min(h, Fraction(17, 6 if z == 0 else 2)/w)
        if j < len(palabra) and t == 2:
            l = max(l, Fraction(3, 2)/w)
        if j == len(palabra):
            assert t == 2
            visita = w
            h = min(h, Fraction(3, 2)/w)
    assert (z, c) == (1, 0) and l < h
    return l*visita, h*visita


def intercambios():
    # Se corta la órbita de cualquier punto en la primera entrada en
    # el intervalo abierto en que son lícitas UD y DU.
    l, h = 1/BETA, TECHO/ALFA
    assert PISO < l < h < TECHO and l*ALFA > h and h*BETA < h
    assert ALFA < l and PISO < ALFA and h*ALFA == TECHO
    activos = [(PISO, TECHO)]
    for k in range(1, 16):
        assert activos
        sig = []
        for x, y in activos:
            if x <= l:
                sig.append((x*ALFA, min(y, l)*ALFA))
            if y >= h:
                sig.append((max(x, h)*BETA, y*BETA))
        activos = sig
    assert not activos and Fraction(256, 243)**22 > 3
    print('Primer intercambio UD o DU en a lo sumo', k, 'posiciones')


def leer():
    lineas = (AQUI/'rutas_visita.txt').read_text(encoding='utf-8').splitlines()
    rutas = []
    for fila in lineas:
        p, q = fila.split()
        assert set(p+q) <= set('01') and p and q
        rutas.append((*intervalo(p, q), p, q))
    assert len(rutas) == 64 and rutas[0][0] == 1 and rutas[-1][1] == Fraction(3, 2)
    assert all(l < a < h < b for (l, h, *_), (a, b, *_) in zip(rutas, rutas[1:]))
    assert max(len(p) for _, _, p, _ in rutas) == 363
    assert max(len(q) for _, _, _, q in rutas) == 47
    assert rutas[-1][2:] == (SALIDA, COLA)
    print('Rutas por pasos adicionales', sorted(Counter(len(q) for _, _, _, q in rutas).items()))
    assert min(x[1]-y[0] for x, y in zip(rutas, rutas[1:])) > Fraction(1, 1000)
    print('Los 63 solapamientos interiores superan 1/1000')
    return rutas


def armar(i, p, ruta, cambiar=False):
    # Se recupera la palabra completa a partir de la fecha y su peso.
    l, h, salida, fin = ruta
    d, a = i-len(salida), p-salida.count('1')
    k = 8*a-5*d
    assert d >= 21 and k > 0 and 22*k > d
    w = ALFA
    bloques = [SUBE]
    posiciones = []
    for j in range(1, k):
        if 1/BETA < w < TECHO/ALFA and j+1 < k:
            posiciones.append(j)
        if w*ALFA < TECHO:
            bloques.append(SUBE)
            w *= ALFA
        else:
            bloques.append(BAJA)
            w *= BETA
        assert PISO <= w < TECHO
    assert len(posiciones) >= max(0, (i-407)//330)
    if cambiar:
        for j in posiciones:
            assert bloques[j:j+2] == [SUBE, BAJA]
            bloques[j:j+2] = [BAJA, SUBE]
    palabra = ''.join(bloques)+salida
    assert len(palabra) == i and palabra.count('1') == p and w == Fraction(3**a, 1 << d)
    return palabra+fin


def comprobar(i, p, ruta, cambiar=False):
    palabra = armar(i, p, ruta, cambiar)
    h = len(palabra)
    n = recuperar(palabra)+(1 << h)
    x, y, u, v = n, n+1, 0, 0
    primera = None
    for j, a in enumerate(map(int, palabra)):
        assert n <= x and 2*max(x, y) <= 17*n and x != y
        assert x % 2 == a
        if j and primera is None and x % 3 == 2 and (2*x-1)//3 < n:
            primera = j
            assert u == p
        u, v = u+x % 2, v+y % 2
        x, y = paso(x), paso(y)
    assert n <= x == y and 2*x <= 17*n and u == v and primera == i
    return n % (1 << i)

# d incluye las cuatro entradas tras la marca (0,2,59).
VENTANAS = ((4, 0), (22, 11), (25, 13), (28, 15), (31, 17), (33, 18),
            (36, 20), (39, 22), (41, 23), (44, 25), (47, 27))


def union(tramos):
    # Se juntan únicamente abiertos con intersección no vacía.
    salida = []
    for l, h in sorted(tramos):
        if l >= h:
            continue
        if not salida or l >= salida[-1][1]:
            salida.append((l, h))
        else:
            salida[-1] = salida[-1][0], max(h, salida[-1][1])
    return salida


def posibles():
    # Un control independiente de las rutas. Sólo se usan las ternas
    # del cierre previo a la marca, sin los extremos de las bandas.
    texto = (AQUI/'UnaDatos.lean').read_text(encoding='utf-8')
    ternas = {tuple(map(int, v)) for v in re.findall(r'⟨(\d+),(\d+),(\d+),\(', texto)}
    assert len(ternas) == 190
    marca = (0, 2, 59)
    assert marca not in ternas
    tope = lambda z: Fraction(17, 6 if z == 0 else 2)
    medio = Fraction(3, 2)
    capa = {(z, c, t): [(medio if t % 3 == 2 else Fraction(1), tope(z))]
            for z, c, t in ternas}
    for _ in range(16):
        sig, finales = defaultdict(list), defaultdict(list)
        for (z, c, t), bandas in capa.items():
            for a in (0, 1):
                j, e = arista(z, c, a)
                w = (3**a*t+a)*41 % 81
                v = j, e, w
                if v not in ternas and v != marca:
                    continue
                for l, h in bandas:
                    lo = max(Fraction(1), l*3**a/2)
                    hi = min(tope(j), h*3**a/2)
                    if w % 3 == 2:
                        if a == 0:
                            finales[j, e].append((lo, min(hi, medio)))
                        lo = max(lo, medio)
                    if v != marca and lo < hi:
                        sig[v].append((lo, hi))
        capa = {v: union(t) for v, t in sig.items()}
    entradas = {k: union(t) for k, t in finales.items()}

    # Se admite toda combinación de estados permitidos hasta la marca
    # aun si no concuerdan los restos ternarios después de la visita.
    inversas = defaultdict(set)
    for z, c, _ in ternas:
        for a in (0, 1):
            inversas[arista(z, c, a)].add((z, c, a))
    capa = {(0, 2): [(Fraction(1), Fraction(532, 500))]}
    acumulada = []
    for d in range(4, 48):
        for k, bandas in capa.items():
            for l, h in bandas:
                for x, y in entradas.get(k, []):
                    acumulada.append((max(l, x), min(h, y)))
        acumulada = union(acumulada)
        yield d, acumulada.copy()
        sig = defaultdict(list)
        for k, bandas in capa.items():
            for z, c, a in inversas[k]:
                for l, h in bandas:
                    sig[z, c].append((max(Fraction(1), 2*l/3**a), min(tope(z), 2*h/3**a)))
        capa = {k: union(t) for k, t in sig.items()}


def verificar_ventanas():
    filas = (AQUI/'rutas_minimas.txt').read_text(encoding='utf-8').splitlines()
    rutas = []
    for fila in filas:
        p, q = fila.split()
        assert set(p+q) <= set('01') and 0 < len(p) <= 363 and 4 <= len(q) <= 47
        rutas.append((*intervalo(p, q), p, q))
    assert len(rutas) == 74 and len(set(rutas)) == 74
    for d, permitidas in posibles():
        reales = union((l, h) for l, h, p, q in rutas if len(q) <= d)
        formula = []
        for j, a in VENTANAS:
            if j <= d:
                piso = Fraction(1 << (j-4), 3**a)
                formula.append((piso, min(Fraction(3, 2), piso*TECHO)))
        assert permitidas == reales == union(formula), (d, permitidas, reales)
    assert reales == [(1, Fraction(3, 2))]
    print('Coinciden las 74 rutas, las 11 ventanas y la exclusión en los 44 plazos de 4 a 47')
    return rutas


def fechas(hasta):
    p, a = 0, 1
    for i in range(1, hasta+1):
        if a < 1 << i:
            p += 1
            a *= 3
        if i >= 384 and a*2 < 3 << i:
            assert 1 << i < a < 3 << (i-1)
            yield i, p, Fraction(a, 1 << i)


def calendario(rutas, cortes, fisico):
    anteriores = leer()
    # Para el barrido completo se comprueba la separación entera sin hipótesis externas.
    v = 1
    for j in range(2, max(cortes)+44):
        if v*3 < 1 << j:
            v *= 3
        assert v < 1 << j < 3*v and v <= ((1 << j)-v)*j**14
    print('Separación exacta desde 2 hasta', max(cortes)+43)
    puntos, pruebas = [], {}
    anteriores_probadas = set()
    datos = {}
    for i, p, s in fechas(max(cortes)):
        opciones = [(len(r[3]), j) for j, r in enumerate(rutas) if r[0] < s < r[1]]
        d, j = min(opciones)
        ant = min(len(q) for l, h, _, q in anteriores if l < s < h)
        datos[i] = d, ant
        assert d <= ant
        for _, u in opciones:
            pruebas.setdefault(u, (i, p))
        for ix, r in enumerate(anteriores):
            if ix not in anteriores_probadas and r[0] < s < r[1]:
                comprobar(i, p, r)
                anteriores_probadas.add(ix)
        if i <= fisico or i == 946:
            comprobar(i, p, rutas[j])
        if i == 946:
            assert p == 597 and 11660 < 10000*s < 11669 and d == 47
            print('Testigo de 47, i, p, H', i, p, i+d)
    if max(cortes) >= 4096:
        assert len(pruebas) == len(rutas) and len(anteriores_probadas) == len(anteriores)
    for j, (i, p) in pruebas.items():
        r = comprobar(i, p, rutas[j])
        otro = comprobar(i, p, rutas[j], True)
        if i >= 737:
            assert r != otro
    print('Rutas probadas en ambos catálogos y fecha final de control',
          len(anteriores_probadas), len(pruebas), fisico)
    for limite in cortes:
        xs = [i for i in datos if i <= limite]
        print('Calendario, índice, fechas, otras fuera del intervalo', limite, len(xs),
              limite-383-len(xs))
        print('Plazo, fórmula, unión, pendientes, primera pendiente')
        for d in PLAZOS:
            codigos = [int(datos[i][1] <= d)+2*int(datos[i][0] <= d) for i in xs]
            assert 1 not in codigos
            fila = punto('abc_calendario_uno', limite, d, xs, codigos)
            puntos.append(fila)
            f = fila['ninguna']
            print(d, len(fila['ambas']), len(xs)-len(f), len(f), f[0] if f else '-')
    return puntos


def precision(base):
    # Un voto por fecha. Un acierto requiere cubrir todos sus prefijos en ese H.
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        datos = db.execute("""SELECT indice, uno, resto, cuatro, cantidad
            FROM fase3ramas WHERE fecha='2026-12-14' ORDER BY indice,uno""").fetchall()
    puntos = []
    for h in sorted({f[0] for f in datos}):
        grupos = defaultdict(list)
        iguales = tarde = 0
        for H, i, resto, j, cantidad in datos:
            if H != h:
                continue
            if j == i:
                iguales += cantidad
            else:
                tarde += cantidad
            r = x = int(resto)
            p = 0
            assert 0 < r < 1 << i
            for _ in range(i):
                p += x % 2
                x = paso(x)
            b = 2*3**(p-1)
            assert x % 3 == 2 and (2*x-1)//3 < r and b < 1 << i
            assert ((i-1)**14+1)*b <= ((i-1)**14 << i)
            grupos[i].append((r, b))
        print('H, fechas, clases simultáneas, posteriores', h, len(grupos), iguales, tarde)
        print('Bits, fórmula, unión, pendientes')
        xs = sorted(grupos)
        for l in BITS:
            codigos = []
            for i in xs:
                f = c = True
                for r, b in grupos[i]:
                    t = r % (1 << min(i, l))
                    f &= 3*t > i*((i-1)**14+1)
                    c &= 3*t*((1 << i)-b) > i << i
                assert not f or c
                codigos.append(int(f)+2*int(c))
            fila = punto('abc_umbral_uno', h, l, xs, codigos)
            puntos.append(fila)
            print(l, len(fila['ambas']), len(xs)-len(fila['ninguna']), len(fila['ninguna']))
    return puntos


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    parser.add_argument('--cortes', type=int, nargs='+', default=[512, 1100, 4096])
    parser.add_argument('--fisico', type=int)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    if args.fisico is None:
        args.fisico = max(args.cortes)
    if not 384 <= args.fisico <= max(args.cortes) or min(args.cortes) < 386:
        parser.error('Se requieren cortes a partir de 386 y un control físico entre 384 y el máximo.')
    intercambios()
    filas = calendario(verificar_ventanas(), args.cortes, args.fisico)
    filas += precision(args.base)
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                               encoding='utf-8')
