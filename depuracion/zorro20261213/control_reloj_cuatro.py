"""Gatas y Ratón. Fechas, firmas y plazos de la primera visita de cuatro."""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
import json
from pathlib import Path
import re

from control_bandas_fase3 import punto
from control_calendario_uno import armar, PISO, union, VENTANAS
from control_coste import recuperar
from control_franjas import arista
from control_reinicios import paso
from control_rotacion_visita import COLA, inversas, SALIDA, SUBE, TECHO

AQUI = Path(__file__).resolve().parent
MEDIO = Fraction(3, 2)
MAXIMO = Fraction(12393, 8192)
MARCA = (0, 11, 47)
FIRMAS = ((0, 7, 38), (0, 11, 5), (0, 11, 38), MARCA, (0, 11, 59), (0, 14, 47), (1, 3, 5))
CORTES = (41, 47, 51, 52, 59, 60, 61, 71, 74, 77, 79, 82, 85, 92, 93)
BANDAS = [(Fraction(1), Fraction(4131, 4096)),
          (Fraction(65536, 59049), Fraction(37179, 32768)),
          (Fraction(19683, 16384), Fraction(334611, 262144)),
          (Fraction(1024, 729), MEDIO)]


def firmas(nombre):
    texto = (AQUI/(nombre+'Datos.lean')).read_text(encoding='utf-8')
    return {tuple(map(int, v)) for v in re.findall(r'⟨(\d+),(\d+),(\d+),\(', texto)}


def techo(z):
    return Fraction(17, 6 if z == 0 else 2)


def avanzar(estado, a):
    z, c, t = estado
    return (*arista(z, c, a), (3**a*t+a)*41 % 81)


def entradas(cuatro):
    # Mirar las 90 fechas anteriores, ignorando los extremos de las
    # bandas originales. Una terna previa no puede ser una firma de salida.
    assert len(cuatro) == 102 and not cuatro.intersection(FIRMAS)
    capa = {k: [(MEDIO if k[2] % 3 == 2 else Fraction(1), techo(k[0]))] for k in cuatro}
    for _ in range(90):
        sig, fin = defaultdict(list), defaultdict(list)
        for k, segmentos in capa.items():
            for a in (0, 1):
                b = avanzar(k, a)
                if b not in cuatro and b not in FIRMAS:
                    continue
                for l, h in segmentos:
                    x = max(Fraction(1), l*3**a/2)
                    y = min(techo(b[0]), h*3**a/2)
                    if b in FIRMAS and not a:
                        fin[b].append((x, min(y, MEDIO)))
                    if b[2] % 3 == 2:
                        x = max(x, MEDIO)
                    if b in cuatro and x < y:
                        sig[b].append((x, y))
        capa = {k: union(v) for k, v in sig.items()}
    return {k: union(fin[k]) for k in FIRMAS}


def retroceder(una, libre):
    # Hasta la marca de uno sólo se retiene el par (z,c). En el modo
    # libre se puede terminar la observación sin alcanzar la marca.
    assert len(una) == 190 and set(FIRMAS) <= una
    padres = defaultdict(set)
    for z, c, _ in una:
        for a in (0, 1):
            padres[arista(z, c, a)].add((z, c, a))
    capa = {(z, c): [(Fraction(1), techo(z))] for z, c, _ in una} if libre else {}
    for k in range(151 if libre else 90):
        capa[0, 2] = [(Fraction(1), Fraction(532, 500))]
        yield k, capa
        sig = defaultdict(list)
        for par, bandas in capa.items():
            for z, c, a in padres[par]:
                for l, h in bandas:
                    sig[z, c].append((max(Fraction(1), 2*l/3**a), min(techo(z), 2*h/3**a)))
        capa = {u: union(v) for u, v in sig.items()}


def cruzar(antes, despues):
    return union((max(x, l), min(y, h)) for x, y in antes for l, h in despues)


def ruta(p, q, adelanto=False):
    assert p and q and set(p+q) <= set('01')
    estado = (0, 7, 37)
    l, h, w = PISO, TECHO, Fraction(1)
    for j, a in enumerate(map(int, p+q), 1):
        estado = avanzar(estado, a)
        z, c, t = estado
        assert 0 <= z <= 4 and (c > 0 or j == len(p+q) and (z, c) == (1, 0))
        w = w*3**a/2
        l, h = max(l, 1/w), min(h, techo(z)/w)
        if j < len(p):
            for u, nivel in enumerate(inversas(t, 4)):
                l = max(l, Fraction(3**max(b for _, b in nivel), 2**u)/w)
        elif j == len(p):
            assert t % 3 == 2 and estado in FIRMAS
            firma, sitio = estado, w
            if adelanto:
                assert firma == MARCA and t == 47
                l = max(l, MEDIO/w)
                h = min(h, Fraction(27, 16)/w)
            else:
                h = min(h, MEDIO/w)
    assert (z, c) == (1, 0) and l < h
    return firma, l*sitio, h*sitio, p, q


def verificar():
    cuatro, una = firmas('MarcaCuatro'), firmas('Una')
    previas = entradas(cuatro)
    rutas = [ruta(*fila.split()) for fila in
             (AQUI/'rutas_simultaneas.txt').read_text(encoding='utf-8').splitlines()]
    assert len(rutas) == len(set(rutas)) == 32
    assert max(len(p) for _, _, _, p, _ in rutas) == 55
    assert max(len(q) for _, _, _, _, q in rutas) == 93
    anterior = []
    for k, estado in retroceder(una, False):
        d = k+4
        for f in FIRMAS:
            necesario = cruzar(previas[f], estado.get(f[:2], []))
            realizado = union((l, h) for j, l, h, _, q in rutas if j == f and len(q) <= d)
            assert necesario == realizado, (d, f)
        total = union((l, h) for _, l, h, _, q in rutas if len(q) <= d)
        if total != anterior:
            print('Cambio de cobertura por fecha', d, len(total))
        anterior = total
    assert anterior == BANDAS
    for k, libre in retroceder(una, True):
        if k == 150:
            break
    for f in FIRMAS:
        segmentos = cruzar(previas[f], libre.get(f[:2], []))
        assert segmentos == union((l, h) for j, l, h, _, _ in rutas if j == f)
        print('Firma', f, 'intervalos', ' '.join(f'({x},{y})' for x, y in segmentos))
    entradas_cortas(cuatro, libre, rutas)
    extra = ruta(SALIDA, COLA, True)
    assert extra[:3] == (MARCA, MEDIO, MAXIMO)
    print('Adelanto estricto', MEDIO, MAXIMO, len(COLA))
    return rutas, extra


def fechas(hasta):
    p, a = 0, 1
    for i in range(1, hasta+1):
        if a < 1 << i:
            a *= 3
            p += 1
        if i >= 22:
            yield i, p, Fraction(a, 1 << i)


def entradas_cortas(cuatro, libre, rutas):
    # En 22..110 fechas hay menos de 90 transiciones desde la fila inicial.
    capa = {(2, 4, 44, Fraction(3**14, 1 << 21))}
    n = 0
    for i, _, s in fechas(110):
        sig, fin = set(), set()
        for z, c, t, w in capa:
            for a in (0, 1):
                f = avanzar((z, c, t), a)
                v = w*3**a/2
                if not 1 < v < techo(f[0]):
                    continue
                if f in FIRMAS and not a and v < MEDIO:
                    assert v == s
                    if any(l < v < h for l, h in libre.get(f[:2], [])):
                        fin.add(f)
                if f in cuatro and (f[2] % 3 != 2 or v > MEDIO):
                    sig.add((*f, v))
        capa = sig
        reales = {f for f, l, h, _, _ in rutas if l < s < h}
        assert fin == reales, (i, fin, reales)
        n += len(fin)
        assert not (i < 30 and MEDIO < s < MAXIMO)
    print('Firmas y fechas en 22..110', n)


def minima(i, s, firma, rutas):
    # Entrada y cola se pueden escoger por separado para la misma terna.
    ops = [(p, q) for f, l, h, p, q in rutas if f == firma and l < s < h]
    p = min((x for x, _ in ops), key=len)
    q = min((y for _, y in ops), key=len)
    assert i-len(p) >= 19
    if i < 111:
        _, l, h, _, _ = ruta(p, q)
        assert l < s < h
    return p, q


def fisica(i, peso, firma, p, q, adelanto):
    if i-len(p) == 19:
        assert p.startswith('11')
        palabra = SUBE+p+q
    else:
        palabra = armar(i, peso, (None, None, p, q))
    h = len(palabra)
    n = recuperar(palabra)+(1 << h)
    x, y, u, v = n, n+1, 0, 0
    uno = cuatro = None
    for j, a in enumerate(map(int, palabra)):
        assert x != y and n <= x and 2*max(x, y) <= 17*n and x % 2 == a
        if j == i:
            z = 1+u-v
            c = y-3*x if not z else 3**(z-1)*y-x
            assert (z, c, x % 81) == firma and u == peso
        if cuatro is None:
            # Árbol inverso entero. Aquí se compara cada preimagen con n.
            sitios = [x]
            for _ in range(min(4, j)):
                sitios = [2*b for b in sitios]+[(2*b-1)//3 for b in sitios if b % 3 == 2]
                if min(sitios) < n:
                    cuatro = j
                    break
        if uno is None and j and x % 3 == 2 and (2*x-1)//3 < n:
            uno = j
        u, v = u+x % 2, v+y % 2
        x, y = paso(x), paso(y)
    assert n <= x == y and 2*x <= 17*n and u == v
    assert cuatro == i and uno == i+18*adelanto and h == i+len(q)
    return n


DEMORAS = (19, 27, 38, 46, 57, 65)
PARES = ((4, 61), (22, 41), (28, 74), (28, 93), (33, 52), (33, 60), (33, 71),
         (36, 74), (36, 82), (36, 93), (39, 77), (39, 85), (41, 60))


def contrastar_plazos(rutas):
    # Se incluyen también los extremos interiores, aunque no correspondan
    # a potencias. Cada comparación tiene signo constante entre dos cortes.
    cortes = {Fraction(1), MEDIO}
    for _, l, h, _, _ in rutas:
        cortes.update((l, h))
    for d, a in VENTANAS:
        v = Fraction(1 << (d-4), 3**a)
        cortes.update((v, min(MEDIO, v*TECHO)))

    def par(s):
        uno = min(d for d, a in VENTANAS if 1 < s*3**a/2**(d-4) < TECHO)
        empate = min((len(q) for _, l, h, _, q in rutas if l < s < h), default=None)
        return (uno, empate) if empate else None

    # Las doce ventanas de Lean conservan la unión en cada plazo.
    lean = (AQUI/'CostesSimultaneos.lean').read_text(encoding='utf-8')
    registros = re.findall(r'tramo (\d+) (\d+) (\d+) (\d+) (\d+)', lean)
    assert len(registros) == 12 and 'def escala : Nat := 2^90*3^60' in lean
    assert tuple((int(d), int(a)) for d, a in re.findall(r'uno (\d+) (\d+)', lean)) == VENTANAS
    escala = (1 << 90)*3**60
    assert all(escala % x.denominator == 0 for x in cortes)
    grupos = []
    for fila in registros:
        d, a, b, c, e = map(int, fila)
        assert escala % b == escala % e == 0
        grupos.append((d, Fraction(a, b), Fraction(c, e)))
    for k in range(4, 94):
        assert union((l, h) for d, l, h in grupos if d <= k) == union(
            (l, h) for _, l, h, _, q in rutas if len(q) <= k)
    xs = sorted(cortes)
    assert xs[0] == 1 and xs[-1] == MEDIO
    interiores = {par((l+h)/2) for l, h in zip(xs, xs[1:])}
    assert interiores == set(PARES) | {None}
    assert all(par(x) in interiores for x in xs[1:-1])
    assert {b-a for a, b in PARES} == set(DEMORAS)
    print('Extremos, tramos, parejas de plazos', len(xs), len(xs)-1, len(PARES))
    print('Aumentos posibles', *DEMORAS)


def calendario(rutas, extra, hasta, control):
    datos, pruebas, minimos = {}, {}, {}
    censo = Counter()
    for i, peso, s in fechas(hasta):
        igual = s < MEDIO
        simple = min((d for d, a in VENTANAS if 1 < s*3**a/2**(d-4) < TECHO),
                     default=None) if igual and i >= 384 else None
        if igual and i >= 384:
            assert simple
        opciones = {}
        for j, (f, l, h, p, q) in enumerate(rutas):
            if l < s < h:
                if i >= 111:
                    pruebas.setdefault(j, (i, peso))
                opciones[f] = min(opciones.get(f, 94), len(q))
        adelanto = MEDIO < s < MAXIMO
        assert bool(opciones) == any(l < s < h for l, h in BANDAS)
        assert not (adelanto and opciones)
        for f, d in opciones.items():
            p, q = minima(i, s, f, rutas)
            assert d == len(q)
            if i <= control:
                n = fisica(i, peso, f, p, q, False)
                censo['simultáneas'] += 1
                if i in (28, 98, 434):
                    print('Testigo simultáneo, fecha, peso, H, firma, origen', i, peso, i+d, f, n)
        if adelanto and i <= control:
            n = fisica(i, peso, MARCA, *extra[3:], True)
            censo['adelantos'] += 1
            if i == 85:
                print('Testigo estricto, fecha, peso, H, origen', i, peso, i+41, n)
        d = min(opciones.values(), default=None)
        if d:
            minimos.setdefault(d, i)
            if simple:
                assert simple <= d
        datos[i] = simple, opciones.get(MARCA), d, adelanto, len(opciones)
    print('Primeras fechas de cada plazo mínimo', sorted(minimos.items()))
    print('Control físico hasta', control, sorted(censo.items()))
    if hasta >= 4096:
        assert len(pruebas) == len(rutas) and minimos[93] == 98
    for j, (i, peso) in pruebas.items():
        f, _, _, p, q = rutas[j]
        fisica(i, peso, f, p, q, False)
    print('Rutas con testigo físico adicional', len(pruebas))
    return datos


def tablas(datos, limites):
    filas = []
    for h in limites:
        xs = [i for i in datos if i <= h]
        ys = [i for i in xs if datos[i][0]]
        s = [i for i in xs if datos[i][2]]
        a = [i for i in xs if datos[i][3]]
        print('Tope, fechas, simultáneas, estrictas, fuera', h, len(xs), len(s), len(a),
              len(xs)-len(s)-len(a))
        print('Simultáneas por plazo mínimo', sorted(Counter(datos[i][2] for i in s).items()))
        print('Simultáneas por cantidad de firmas', sorted(Counter(datos[i][4] for i in s).items()))
        if ys:
            n = sum(bool(datos[i][2]) for i in ys)
            mismos = sum(datos[i][2] == datos[i][0] for i in ys)
            print('Uno, también empatan, mismo plazo, sube, imposible', len(ys), n, mismos,
                  n-mismos, len(ys)-n)
            comunes = [i for i in ys if datos[i][2]]
            pares = Counter((datos[i][0], datos[i][2]) for i in comunes)
            assert set(pares) <= set(PARES) and (h < 4096 or set(pares) == set(PARES))
            print('Parejas entre 384 y', h, sorted(pares.items()))
            for k in (0, 18, 19, 26, 27, 37, 38, 45, 46, 56, 57, 64, 65):
                cod = []
                for i in comunes:
                    extra = datos[i][2]-datos[i][0]
                    cod.append(0 if extra > k else 1 if extra % 19 == 0 else 2)
                if comunes:
                    filas.append(punto('abc_coste_empate', h, k, comunes, cod))
        for k in CORTES:
            cod = [1 if datos[i][2] and datos[i][2] <= k else
                   2 if datos[i][3] and 41 <= k else 0 for i in xs]
            filas.append(punto('abc_reloj_cuatro', h, k, xs, cod))
            if ys:
                marca = [3 if datos[i][1] and datos[i][1] <= k else
                         2 if datos[i][2] and datos[i][2] <= k else 0 for i in ys]
                filas.append(punto('abc_simultaneas', h, k, ys, marca))
    return filas


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--cortes', type=int, nargs='+', default=[110, 512, 1100, 4096])
    lector.add_argument('--fisico', type=int)
    lector.add_argument('--salida', type=Path)
    args = lector.parse_args()
    tope = max(args.cortes)
    if args.fisico is None:
        args.fisico = tope
    if min(args.cortes) < 110 or not 110 <= args.fisico <= tope:
        lector.error('Los cortes empiezan en 110 y el control físico no puede exceder el tope.')
    rutas, extra = verificar()
    contrastar_plazos(rutas)
    datos = calendario(rutas, extra, tope, args.fisico)
    puntos = tablas(datos, args.cortes)
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in puntos),
                               encoding='utf-8')
