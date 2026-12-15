"""Gatas y Ratón. Coste por impar y empaquetado del sitio del representante."""
from argparse import ArgumentParser
from bisect import bisect_right
from collections import Counter, defaultdict
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto
from control_reloj_cuatro import avanzar, firmas
from control_reinicios import paso

AQUI = Path(__file__).resolve().parent
LIMITE = 4096
RESTO = 6000000000000000000
CIFRAS = (0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 21, 160)
BLOQUES = (32, 40, 48, 52, 53, 54, 55, 56, 60, 64, 68, 69, 70, 72, 80, 88,
           96, 104, 110, 111, 112, 128, 511)
TASAS = (100, 105, 110, 115, 120, 125, 130, 135, 140, 143, 144, 145, 150, 155, 158, 159, 160,
         200, 240, 250, 255, 260, 263, 264, 265, 270, 275, 280, 281, 282, 290, 300)


def contar(j, escala, largo):
    # El peso e se cuenta desde el principio de la ventana, donde
    # b/escala <= W < (b+1)/escala. Sólo son filtros necesarios.
    estados = sorted(firmas('MarcaCuatro' if j == 4 else 'Una'))
    assert len(estados) == (102 if j == 4 else 190)
    ids = {k: i for i, k in enumerate(estados)}
    pesos = [3**s for s in range(largo+1)]
    grupos = [(z == 0, t % 3 == 2) for z, _, t in estados]
    saltos = []
    for k in estados:
        aristas = []
        for a in (0, 1):
            u = avanzar(k, a)
            if u in ids:
                aristas.append((a, ids[u]))
        saltos.append(aristas)
    total = [0]*(largo+1)
    for b in range(escala-1, 17*escala//2):
        actual = {0: [1]*len(estados)}
        for i in range(largo+1):
            siguiente = {}
            m = escala << i
            for e, cuenta in actual.items():
                pot = pesos[e]
                lim = 2*1000000*(b+1)*pot
                if lim <= 2*999999*m or 2*b*pot >= 17*m:
                    continue
                admite_alto = lim > 3*999999*m
                admite_derecha = 6*b*pot < 17*m
                cero = siguiente.setdefault(e, [0]*len(estados))
                uno = siguiente.setdefault(e+1, [0]*len(estados))
                for k, n in enumerate(cuenta):
                    if not n:
                        continue
                    techo, piso = grupos[k]
                    if (techo and not admite_derecha) or (piso and not admite_alto):
                        continue
                    total[i] += n
                    for a, u in saltos[k]:
                        if a:
                            uno[u] += n
                        else:
                            cero[u] += n
            actual = siguiente
            if not actual:
                break
    return total


def log_mas_uno(m, unidad):
    # log((m+1)/m) = 2*atanh(1/(2*m+1)).
    b = 2*m+1
    t = 2*unidad//b
    l = j = 0
    while t:
        l += t//(2*j+1)
        t //= b*b
        j += 1
    return l, l+j+2


def registros(bits, guardar):
    # Los errores dirigidos de los dos vecinos son combinaciones lineales
    # de las cotas iniciales. Sólo se resta con signo certificado.
    unidad = 1 << (2*bits+64)
    limite = 1 << bits
    a, b, c, d = 1, 1, 0, 1
    l, h = log_mas_uno(1, unidad)
    x, y = log_mas_uno(2, unidad)
    salida = []
    cambio = True
    mayor = pasos = 0
    while True:
        assert 0 < x <= y and 0 < l <= h
        assert a*d-b*c == 1 and b <= limite and d <= limite
        if cambio:
            g = (unidad-1)//l+1
            mayor = max(mayor, (g-1)//d+1)
            if d <= guardar:
                salida.append((d, g, c))
        if b+d > limite:
            break
        cambio = l > y
        if cambio:
            c, d = a+c, b+d
            l, h = l-y, h-x
        else:
            assert x > h
            a, b = a+c, b+d
            x, y = x-h, y-l
        pasos += 1
    print('Escala binaria, mediantes, techo G/q, cifras últimas', bits, pasos, mayor, b.bit_length(), d.bit_length())
    assert mayor <= 2**20
    return salida

def empaquetar(j, tabla, bajas):
    # Fraccionar en bloques iguales de longitud s y un último resto.
    # Se minimiza el número de códigos entre todos los s ya disponibles.
    nombre = 'abc_cupo_'+('uno' if j == 1 else 'empate')
    xs = list(range(53, 512))
    minimos = {}
    puntos = []
    primero = None
    print('Presupuesto y primer corte completo', j)
    for s in range(1, 512):
        grupos = [[], [], [], []]
        for l in xs:
            r = max(RESTO, (1 << (l+9))+1)
            k, resto = divmod(l, s)
            cuenta = tabla[s]**k*(tabla[resto] if resto else 1)
            minimos[l] = min(minimos.get(l, cuenta), cuenta)
            n = minimos[l]
            tope = n+l+21
            codigo = 0
            if 256*(n+21) <= r and tope <= 1 << 512:
                d, g, _ = bajas[bisect_right(bajas, (tope+1,))-1]
                assert d <= tope
                por_fecha = (g+1)*(tope+1) < 3*r
                por_peso = 2*(g+1)*(tope+1) < 9*r
                assert not por_fecha or por_peso
                codigo = int(por_fecha)+2*int(por_peso)
            grupos[codigo].append(l)
        if not grupos[0] and primero is None:
            primero = s
            print('Primer corte sin pendientes', j, primero)
        if s in BLOQUES:
            codigos = {l: c for c, grupo in enumerate(grupos) for l in grupo}
            puntos.append(punto(nombre, 511, s, xs, [codigos[l] for l in xs]))
            print(s, 'fórmula, unión, quedan', len(grupos[3]), len(xs)-len(grupos[0]), len(grupos[0]))
        if s == 511:
            assert not grupos[0] and grupos[2] == ([53, 54] if j == 1 else [])
    # La palabra completa sin partir también basta para la prueba.
    for l in xs:
        n = tabla[l]
        tope = n+l+21
        r = max(RESTO, (1 << (l+9))+1)
        assert tope <= 1 << 512 and 256*(n+21) <= r
        d, g, a = bajas[bisect_right(bajas, (tope+1,))-1]
        assert 2*(g+1)*(tope+1) < 9*r
        if l in (53, 54, 55, 511):
            print('L, N, tope, r mínimo, q, a, G', l, n, tope, r, d, a, g)
    return puntos


def exponente(largas):
    xs = list(range(512, 1024))
    cotas = {}
    for j, a, b in [(1, 9, 32), (4, 4, 25)]:
        for l in xs:
            u = largas[j][l]+l+22
            assert u**b <= 1 << (a*l)
            cotas[j, l] = ((u**1000-1).bit_length()+l-1)//l
        print('Milésimas extremas', j, min(cotas[j, l] for l in xs), max(cotas[j, l] for l in xs))
        print('Cupo en 512', j, largas[j][512])
    puntos = []
    for t in TASAS:
        codigos = [int(cotas[1, l] <= t)+2*int(cotas[4, l] <= t) for l in xs]
        assert 1 not in codigos
        puntos.append(punto('abc_exponente_ventana', 1023, t, xs, codigos))
    return puntos


def ramas(base):
    sql = """SELECT indice, uno, cuatro, resto, cantidad FROM fase3ramas
             WHERE fecha='2026-12-14' ORDER BY indice, uno, cuatro, resto"""
    grupos = defaultdict(lambda: defaultdict(list))
    pesos = Counter()
    cercanas = {}
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        for h, i, cuatro, resto, cantidad in db.execute(sql):
            r = x = int(resto)
            p = 0
            for _ in range(i):
                p += x % 2
                x = paso(x)
            b = 1 << i
            delta = b-2*3**(p-1)
            m = (2*x-1)//3
            assert x % 3 == 2 and 0 < m < r < b and delta > 0
            assert (3*r-p)*b*m <= 3*r*(b-delta)*r
            modo = 2 if cuatro < i else int(x % 81 != 47)
            grupos[h][4*i+modo].append((r, b, delta, i, p))
            pesos[h, modo] += cantidad
            if (h, modo) not in cercanas or (r-m)*cercanas[h, modo][1] < r*cercanas[h, modo][0]:
                cercanas[h, modo] = (r-m, r, i, p)
    puntos = []
    for h, poblacion in grupos.items():
        xs = sorted(poblacion)
        for modo in range(3):
            celdas = [x for x in xs if x % 4 == modo]
            if not celdas:
                continue
            print('H, modo, fechas, prefijos, clases', h, modo, len(celdas),
                  sum(len(poblacion[x]) for x in celdas), pesos[h, modo])
            print('Mínimo relativo, r−m, r, i, p', *cercanas[h, modo])
        for l in CIFRAS:
            codigos = []
            for x in xs:
                por_fecha = por_peso = True
                for r, b, delta, i, p in poblacion[x]:
                    suficiente = 3*(r % (1 << l))*delta
                    por_fecha &= suficiente > i*b
                    por_peso &= suficiente > p*b
                codigos.append(int(por_fecha)+2*int(por_peso))
            assert 1 not in codigos
            puntos.append(punto('abc_impares_resto', h, l, xs, codigos))
            if h == 164 and l in (6, 7, 8, 9, 10, 11, 12):
                print('Cifras, aciertos anteriores, nuevos, pendientes', l,
                      codigos.count(3), puntos[-1]['copa'], puntos[-1]['ninguna'])
    return puntos


def generar(base, salida, archivo):
    puntos = ramas(base)
    bajas = registros(LIMITE, 1 << 512)
    cortas, largas = {}, {}
    for j in [1, 4]:
        cortas[j] = contar(j, 16, 511)
        puntos += empaquetar(j, cortas[j], bajas)
        largas[j] = contar(j, 32, 1023)
    puntos += exponente(largas)
    print('Cortes, observaciones', len(puntos), sum(f['total'] for f in puntos))
    if salida:
        salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in puntos),
                          encoding='utf-8')
    if archivo:
        filas = ['L uno16 cuatro16 uno32 cuatro32']
        for l in range(1024):
            valores = [cortas[j][l] if l < 512 else '-' for j in [1, 4]]
            filas.append(' '.join(map(str, [l, *valores, largas[1][l], largas[4][l]])))
        archivo.write_text('\n'.join(filas)+'\n', encoding='utf-8')


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    lector.add_argument('--cupos', type=Path)
    args = lector.parse_args()
    generar(args.base, args.salida, args.cupos)
