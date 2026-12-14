"""Intercambios físicos, dos marcas y precisión simultánea de la selección."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from capturar_20261213 import fila
from control_orden import par, paso, representante, valoracion
from control_precision import CATEGORIAS, clase

# L, r, constante y pendiente de y, umbral de j+r, factores de tres de y+1
FILAS = ((6, 56, 8, 9, 4, 2), (7, 108, 23, 27, 3, 1), (11, 1052, 125, 243, 5, 2))


def unidad(x):
    k = valoracion(x+1, 3)
    return k, 2**k*((x+1)//3**k) % 81


def admite(k, u):
    return u % 3 == 1 or (k >= 2 and u == 56)


def vuelta(x, tope):
    a, b = x, 3*x+2
    p, q = 0, 1
    for i in range(1, tope+1):
        p += a % 2
        q += b % 2
        a, b = paso(a), paso(b)
        if (p == q and a == b) or (p+1 == q and b == 3*a+2):
            return i, False, p, a
        if q+1 == p and a == 3*b+2:
            return i, True, q, b
    return None


def primeros():
    print('L, intercambios, rupturas de la primera marca')
    for l in range(1, 12):
        casos, fallos = 0, []
        for r in range(0, 1 << l, 4):
            a = vuelta(r, l)
            if a is None or a[:2] != (l, True):
                continue
            _, _, p, v = a
            assert vuelta(r+(1 << l), l) == (l, True, p, v+3**p)
            x = next(n for n in range(r, 3 << l, 1 << l) if n % 3 == 2)
            y = v+3**p*(x >> l)
            k, u = unidad(y)
            # El incremento de y por cada clase física es 3^(p+1).
            assert k < p+1
            casos += 1
            if u % 3 != 1:
                fallos.append((r, x, y, k, u))
        assert fallos == ([(1052, 1052, 125, 2, 56)] if l == 11 else [])
        print(l, casos, fallos)
    assert par(1052, 11) == (1, 188, False)
    assert unidad(1052) == (4, 46) and unidad(188) == (3, 56)


def tableros(hasta):
    for l, r, c, p, umbral, a in FILAS:
        for h in range(14, hasta+1):
            for k in range(1, 11):
                datos = {}
                for resto in range(r, 1 << h, 1 << l):
                    t = resto >> l
                    s = valoracion(c+p*t+1, 2)
                    f = min(s, 4-a)+max(k-4, 0) <= umbral
                    expresion = 3**s*((c+p*t+1) >> s)
                    fusion = l+s+2 <= h and expresion % 4 == 3
                    for valor in ((1, 56) if k >= 2 else (1,)):
                        m = 3**(k+4)
                        ternario = 3**k*(valor*pow(2, -k, 81) % 81)-1
                        x = resto + (((ternario-resto)*pow(1 << h, -1, m)) % m << h)
                        assert unidad(x) == (k, valor)
                        largo, v, exito = par(x, l)
                        assert admite(*unidad(v))
                        assert f == (representante(v, 4) < representante(x, 4))
                        assert fusion == (l+largo+2 <= h and exito)
                    datos[resto] = f, fusion
                yield fila('doble_'+str(l), k, h, datos)


def capas(l, umbral, a, h, j):
    cuenta = Counter()
    for k in range(1, j+1):
        # Número de unidades compatibles con cada respuesta al leer j cifras.
        d = j-k
        if not d:
            marcas = {None: 1}
        elif d < 4:
            marcas = {True: 3**(d-1), False: 3**(d-1)-1, None: 1}
        else:
            antes = 3**(d-1)
            nuevas = 3**(d-4) if k >= 2 else 0
            marcas = {True: antes+nuevas, False: antes-nuevas}
        for s in range(h-l):
            f = min(s, 4-a)+max(k-4, 0) <= umbral
            fusiones = {None: 2} if s == h-l-1 else dict.fromkeys((False, True), 1 << (h-l-s-2))
            for marca, n in marcas.items():
                for fusion, t in fusiones.items():
                    cuenta[clase(f, marca, fusion)] += n*t
    return cuenta


def fisico(l, r, minimo, h, j):
    # Comprobar físicamente los casos donde puede fallar el descenso.
    # Aquellos con k inferior al mínimo descienden por la cota común.
    m = (1 << h)*3**j
    salto = 3**minimo << l
    ini = r+(((-1-r)*pow(1 << l, -1, 3**minimo)) % 3**minimo << l)
    n = 3**(j-1) << (h-l)
    cuentas = Counter(descenso=n-m//salto)
    for x in range(ini, m, salto):
        s, v, fusion = par(x, l)
        assert admite(*unidad(v))
        if representante(v, 4) < representante(x, 4):
            cuentas['descenso'] += 1
            continue
        k, u = unidad(x)
        if k >= j:
            marca = None
        else:
            paso_unidad = 3**min(4, j-k)
            signos = {admite(k, t) for t in range(u % paso_unidad, 81, paso_unidad)}
            marca = signos.pop() if len(signos) == 1 else None
        decision = clase(False, marca, fusion if l+s+2 <= h else None)
        cuentas[decision] += 1
        if decision in ('solo_binaria', 'solo_ternaria', 'ambas'):
            respuestas = set()
            for b in range(4*81):
                z = x+b*m
                respuestas.add(admite(*unidad(z)) and not par(z, l)[2])
                if len(respuestas) == 2:
                    break
            assert respuestas == {True, False}
    return cuentas


def cortes(bits, ternarias):
    masas = {}
    print('h J total', *CATEGORIAS, 'indecisas anteriores y actuales')
    for h in range(14, bits+1):
        for j in range(13, ternarias+1):
            conjunto = Counter()
            for l, r, c, p, umbral, a in FILAS:
                datos = capas(l, umbral, a, h, j)
                minimo = 1+umbral+a
                if (h, j) == (14, 13):
                    assert datos == fisico(l, r, minimo, h, j)
                total = 3**(j-1) << (h-l)
                assert sum(datos.values()) == total
                assert datos['ambas'] == 8
                assert datos['solo_binaria'] == 28*3**(j-minimo-3)-2
                assert datos['solo_ternaria'] == 2**(h-l+1)-4
                conjunto.update(datos)
                yield dict(serie='doble_'+str(l), fecha='2026-12-13', bits=h, ternarias=j,
                           total=total, **{nombre: datos[nombre] for nombre in CATEGORIAS})
            total = 49*3**(j-1) << (h-11)
            assert sum(conjunto.values()) == total
            antes = 10*3**(j-7)+3*2**(h-8)
            u = sum(conjunto[n] for n in CATEGORIAS[-3:])
            assert u == 868*3**(j-11)+49*2**(h-10)+6
            masas[h, j] = Fraction(u, total)
            if (h <= 15 and j <= 14) or (h, j) == (bits, ternarias):
                print(h, j, total, *(conjunto[n] for n in CATEGORIAS), antes, u)
            if h > 14 and j > 13:
                mixto = masas[h-1, j-1]-masas[h, j-1]-masas[h-1, j]+masas[h, j]
                assert mixto == Fraction(12, total)
    print('Diferencias mixtas cotejadas', (bits-14)*(ternarias-13))


def guardar(datos, destino):
    lineas = [json.dumps(f, separators=(',', ':')) for f in datos]
    if destino:
        destino.write_text('\n'.join(lineas)+'\n', encoding='utf-8')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--bits', type=int, required=True)
    parser.add_argument('--ternarias', type=int, required=True)
    parser.add_argument('--salida', type=Path)
    parser.add_argument('--precision', type=Path)
    args = parser.parse_args()
    if args.hasta < 14 or args.bits < 14 or args.ternarias < 13:
        parser.error('Los mínimos de este control son 14, 14 y 13')
    primeros()
    guardar(tableros(args.hasta), args.salida)
    guardar(cortes(args.bits, args.ternarias), args.precision)
