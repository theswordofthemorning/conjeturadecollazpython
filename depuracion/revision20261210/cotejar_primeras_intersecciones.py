"""Cuenta cada pareja de orígenes una vez en la primera baldosa que comparte."""
import argparse
from collections import Counter
from itertools import combinations
from math import comb


def paso(n, atajo):
    if n % 2 == 0:
        return n // 2
    triple = 3 * n + 1
    return triple // 2 if atajo else triple


def arbol(limite, atajo, presupuesto):
    profundidad = {1: 0}
    for n in range(2, limite + 1):
        x = n
        camino = {}
        while x not in profundidad:
            if x in camino or len(camino) >= presupuesto:
                raise ValueError(f'Origen {n}: ciclo o presupuesto agotado en {x}.')
            camino[x] = None
            x = paso(x, atajo)
        h = profundidad[x]
        for y in reversed(camino):
            h += 1
            profundidad[y] = h
    return profundidad


def contar(limite, atajo, presupuesto):
    profundidad = arbol(limite, atajo, presupuesto)
    periodo = 2 if atajo else 3
    por_altura = Counter(profundidad[n] for n in range(1, limite + 1))
    por_fase = Counter()
    for h, cantidad in por_altura.items():
        por_fase[h % periodo] += cantidad
    relojes = (sum(comb(v, 2) for v in por_altura.values()),
               sum(comb(v, 2) for v in por_fase.values()))
    ramas = Counter()
    pares_en_hijos = Counter()
    primeras = Counter()
    desplazadas = Counter()
    desde_origen = 0
    bifurcaciones = Counter()
    for y in sorted(profundidad, key=profundidad.get, reverse=True):
        es_origen = int(y <= limite)
        ramas[y] += es_origen
        pares = comb(ramas[y], 2)
        primeras[y] = pares - pares_en_hijos[y]
        comparables = es_origen * (ramas[y] - 1)
        desde_origen += comparables
        genuinas = primeras[y] - comparables
        if genuinas:
            modulo, resto = (3, 2) if atajo else (6, 4)
            assert y % modulo == resto
            bifurcaciones[y] = genuinas
        if not atajo and y % 6 == 4:
            impar = (y - 1) // 3
            if impar != 1:
                desplazadas[y] = ramas[impar] * (ramas[2 * y] + es_origen)
        if y != 1:
            padre = paso(y, atajo)
            ramas[padre] += ramas[y]
            pares_en_hijos[padre] += pares
    assert ramas[1] == limite and primeras.total() == comb(limite, 2)
    assert desde_origen + bifurcaciones.total() == primeras.total()
    mayor = None
    if atajo and bifurcaciones:
        y = bifurcaciones.most_common(1)[0][0]
        impar = (2 * y - 1) // 3
        assert ramas[impar] * ramas[2 * y] == bifurcaciones[y]
        mayor = (y, impar, ramas[impar], 2 * y, ramas[2 * y])
    return +primeras, +desplazadas, desde_origen, bifurcaciones, mayor, relojes


def por_parejas(limite, atajo):
    rutas = {}
    for n in range(1, limite + 1):
        camino = [n]
        while camino[-1] != 1:
            camino.append(paso(camino[-1], atajo))
        rutas[n] = camino
    primeras = Counter()
    iguales = sincronos = 0
    for a, b in combinations(rutas, 2):
        ruta_b = set(rutas[b])
        y = next(x for x in rutas[a] if x in ruta_b)
        primeras[y] += 1
        x, z = a, b
        alcance = max(len(rutas[a]), len(rutas[b])) + 3
        for t in range(alcance):
            if x == z:
                sincronos += 1
                iguales += t < min(len(rutas[a]), len(rutas[b]))
                break
            x, z = paso(x, atajo), paso(z, atajo)
    return primeras, (iguales, sincronos)


def cotejar(limite, presupuesto, literal):
    clasico, movidas, _, _, _, reloj_c = contar(limite, False, presupuesto)
    atajo, _, comparables, genuinas, mayor, reloj_t = contar(limite, True, presupuesto)
    convertido = clasico.copy()
    for y, cuenta in movidas.items():
        convertido[y] -= cuenta
        convertido[y // 2] += cuenta
    assert convertido == atajo and movidas.total() == genuinas.total()
    if limite <= literal:
        assert (clasico, reloj_c) == por_parejas(limite, False)
        assert (atajo, reloj_t) == por_parejas(limite, True)
    print(f'N={limite}, parejas={atajo.total()}, primera en un origen={comparables}, '
          f'por dos ramas={genuinas.total()}, baldosas con dos ramas={len(genuinas)}.')
    print(f'Cambian de primera baldosa al abreviar={movidas.total()}. '
          f'Mayores confluencias por dos ramas en el atajo={genuinas.most_common(5)}.')
    if mayor:
        y, impar, izquierda, par, derecha = mayor
        print(f'En {y} llegan {izquierda} orígenes por {impar} y {derecha} por {par}.')
    print(f'Con reloj igual (hasta 1, con ciclo): atajo={reloj_t}, clásico={reloj_c}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--limites', type=int, nargs='+', required=True)
    ap.add_argument('--presupuesto', type=int, required=True)
    ap.add_argument('--literal-hasta', type=int, required=True)
    args = ap.parse_args()
    if min(args.limites) < 1 or args.presupuesto < 1 or args.literal_hasta < 0:
        ap.error('Límites y presupuesto positivos, cotejo literal no negativo.')
    for limite in args.limites:
        cotejar(limite, args.presupuesto, args.literal_hasta)
