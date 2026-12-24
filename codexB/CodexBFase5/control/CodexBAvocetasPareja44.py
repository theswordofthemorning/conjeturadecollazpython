"""Avocetas. La última pareja de 44 bits y sus fechas de cruce.

El índice i de la regla equivale a h-1 si h es el largo común.
Las dos ramas llegan a z en las fechas 14 y 8. Se miden los pasos de T
desde cero. La cuenta por saldo recorre palabras, la literal sólo órbitas.
"""

import argparse
import csv
from collections import Counter
from pathlib import Path


def exige(h, *datos):
    if not h:
        raise ArithmeticError(datos)


def ramas(t):
    return 9455+16384*t, 11967+20736*t, 102242+177147*t


def recorre(n, d):
    """Devuelve el primer cruce, el primer descenso y todas las visitas."""
    x = n
    potencia = 1
    cruce = baja = 0
    camino = [x]
    for j in range(1, d+1):
        if x % 2:
            x = 3*x+1
            potencia *= 3
        x //= 2
        camino.append(x)
        if not cruce and potencia < 1 << j:
            cruce = j
        if not baja and x < n:
            baja = j
    return cruce, baja, camino


def caso(t, h):
    x, y, z = ramas(t)
    p, r, a = recorre(x, 14+h)
    q, s, b = recorre(y, 8+h)
    exige(x < y and 81*x+33 == 64*y, t)
    exige(a[14:] == b[8:] and a[14] == z, "destino", t)
    exige(not set(a[:14]).intersection(b[:9]) and z not in b[:8], "primera", t)
    exige((not p or p > 14) and (not q or q > 8), "firmes", t)
    exige(p == r and q == s, "baja", t)
    if p and q and p-14 == q-8:
        return p-14
    return 0


def minimos(n):
    lista = [0]
    p = 1
    for i in range(1, n+1):
        if p < 1 << i:
            p *= 3
            lista.append(lista[-1]+1)
        else:
            lista.append(lista[-1])
        exige((1 << i) <= p < 3*(1 << i), i)
    return lista


def semilla(h, m):
    """h pasos después de la reunión, primero todos los unos."""
    w = m[7+h]-7
    exige(0 <= w < h)
    modulo = 1 << h
    # Si z+1 = 2^w b, tras w impares queda 3^w b-1.
    b = pow(3**w, -1, 1 << (h-w))
    z = ((1 << w)*b-1) % modulo
    t = (z-102242)*pow(177147, -1, modulo) % modulo
    exige(ramas(t)[2] % modulo == z)
    return t


def literal(d):
    datos = Counter()
    for t in range(1 << d):
        h = caso(t, d)
        if h:
            datos[h] += 1
    return datos


def fechas(hasta, corto, muestras):
    m = minimos(hasta+15)
    vistos = literal(corto)
    # Todos los sufijos binarios aparecen una vez en los parámetros
    # módulo 2^h. Antes del primer cruce la rama corta es la restrictiva.
    pesos = {7: 1}
    firmes = 1
    anterior = cantidad = 0
    resultado = []
    filas = []
    for h in range(1, hasta+1):
        candidatos = Counter()
        for w, c in pesos.items():
            candidatos[w] += c
            candidatos[w+1] += c
        cota = m[8+h]
        cruces = parejas = 0
        for w in list(candidatos):
            if w < cota:
                c = candidatos.pop(w)
                cruces += c
                if 3**(w+4) < 1 << (14+h):
                    parejas += c
        pesos = candidatos
        quedan = sum(pesos.values())
        exige(2*firmes == quedan+cruces, "total", h)
        firmes = quedan
        regla = h >= 3 and m[14+h] == m[7+h]+5
        exige(regla == (parejas > 0), "fecha", h)
        if h <= corto:
            exige(vistos[h] == parejas << (corto-h), "literal", h)
        if regla:
            if anterior:
                exige(h-anterior in (1, 2, 3), "retorno", h)
            anterior = h
            cantidad += 1
        if h >= 3:
            n = h-2
            exige(cantidad+4*n+sum(m[10:17]) == sum(m[10+n:17+n]), "extremos", h)
        if h in muestras or h <= corto or h == hasta:
            resultado.append((h, 14+h, 8+h, m[7+h], m[14+h], int(regla),
                              cantidad, cruces, parejas, firmes))
            if regla:
                t = semilla(h, m)
                for q in (0, 1, 14+h):
                    exige(caso(t+(1 << h)*q, h) == h, "semilla", h, t, q)
                filas.append((h, t, *ramas(t)))
    return resultado, filas


def escribe(ruta, nombres, datos):
    with ruta.open("w", encoding="ascii", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(nombres.split())
        w.writerows(datos)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, required=True)
    p.add_argument("--literal", type=int, required=True)
    p.add_argument("--muestras", type=int, nargs="*", required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    exige(1 <= a.literal <= a.hasta and all(1 <= j <= a.hasta for j in a.muestras))
    exige(caso(804438989, 674) == 674)
    datos, filas = fechas(a.hasta, a.literal, set(a.muestras))
    a.salida.mkdir(parents=True, exist_ok=False)
    escribe(a.salida/"fechas.csv", "cola paso_a paso_b peso_antes peso_despues posible "
            "acumuladas cruces_b simultaneos firmes_b", datos)
    escribe(a.salida/"ejemplos.csv", "cola parametro origen_a origen_b destino", filas)


if __name__ == "__main__":
    principal()
