"""Avocetas. Dos controles enteros de la cota de coste y de sus extremos.

Se incluyen todos los índices desde cero. H pasos requieren las H
primeras paridades. Sólo deben ser firmes las H-1 fechas anteriores.
"""

import argparse
import csv
from fractions import Fraction
from pathlib import Path

BLOQUES = (2, 3, 5, 8, 11, 19, 46, 65, 84, 485, 1054)
ESCALA = 10**9


def exige(h, *datos):
    if not h:
        raise ArithmeticError(datos)


def potencia3(d):
    # Devuelve la mayor potencia de tres que no supera 2^d y la
    # primera que la alcanza. Se trabaja sin logaritmos redondeados.
    x = 1 << d
    y = 1
    while 3*y <= x:
        y *= 3
    return y, y if y == x else 3*y


def tabla(limite):
    cubre = [potencia3(i) for i in range(limite+1)]
    tasa = ESCALA
    margen = 0
    for b in BLOQUES:
        valor = 0
        izquierda = 0
        for i in range(b):
            j = b-i
            u = (ESCALA << i)//cubre[i][1]+1
            v = ((ESCALA*cubre[j][0]) >> j)+1
            valor += max(u, v)
            izquierda += u < v
        # Lectura separada. Se prueban todas las posiciones posibles
        # del máximo y se redondea hacia arriba en cada término.
        pref = [0]
        ant = [0]
        for i in range(b):
            pref.append(pref[-1]+(ESCALA << i)//cubre[i][1]+1)
            ant.append(ant[-1]+(ESCALA*cubre[i+1][0]//(1 << (i+1)))+1)
        valores = [ant[p]+pref[b-p] for p in range(b)]
        exige(max(valores) == valor, b, max(valores), valor)
        nueva = (valor+b-1)//b if b < BLOQUES[-1] else 607200000
        exige(valor <= b*nueva <= b*tasa, b, nueva)
        margen += (tasa-nueva)*(b-1)
        tasa = nueva
        yield b, valor, izquierda, valores.index(valor), tasa, margen
    exige(tasa == 607200000 and margen < 5*ESCALA, tasa, margen)


def extremas(hasta):
    n = y = w = 0
    z = p = 1
    f = 0
    total = Fraction()
    for j in range(hasta):
        # n realiza las primeras j paridades con peso mínimo.
        # Para el máximo de largo j+1 el último paso ha de ser impar.
        exige(n < z and z*y == p*n+f and z <= p < 3*z)
        x = n if y%2 else n+z
        extra = 3*f+z
        coste = Fraction(extra, 3*p)
        exige(4*coste == 1+total+Fraction(z, 3*p), "suma", j)
        exige(5000*extra < (759*(j+1)+7500)*3*p, "borde", j)
        yield j+1, x, w+1, extra, coste
        total += Fraction(z, p)
        impar = int(2*z > p)
        if y%2 != impar:
            n += z
            y += p
        if impar:
            y = (3*y+1)//2
            w += 1
            f = extra
            p *= 3
        else:
            y //= 2
        z *= 2


def literal(h):
    # Lee órbitas directamente desde todos los restos y obtiene
    # el sumando del destino, sin construir el vector de peso mínimo.
    tope = 1 << h
    mejor = Fraction(-1)
    elegido = None
    firmes = empates = 0
    for n in range(tope):
        y, potencia = n, 1
        for i in range(h):
            if potencia < 1 << i:
                break
            if y%2:
                potencia *= 3
                y = (3*y+1)//2
            else:
                y //= 2
        else:
            firmes += 1
            a = tope*y-potencia*n
            if a*mejor.denominator > mejor.numerator*potencia:
                mejor, elegido, empates = Fraction(a, potencia), n, 1
            elif a*mejor.denominator == mejor.numerator*potencia:
                empates += 1
    return firmes, mejor, elegido, empates


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--literal", type=int, required=True)
    p.add_argument("--alturas", type=int, nargs="+", required=True)
    p.add_argument("--tabla", type=Path, required=True)
    p.add_argument("--extremas", type=Path, required=True)
    a = p.parse_args()
    exige(a.tabla.resolve() != a.extremas.resolve())
    exige(1 <= a.literal and min(a.alturas) >= 1)
    with a.tabla.open("w", encoding="ascii", newline="") as f:
        escribe = csv.writer(f, lineterminator="\n").writerow
        escribe(("largo", "suma", "anteriores_mayores", "posicion", "tasa", "margen"))
        for fila in tabla(max(BLOQUES)):
            escribe(fila)
    with a.extremas.open("w", encoding="ascii", newline="") as f:
        escribe = csv.writer(f, lineterminator="\n").writerow
        escribe(("altura", "origen", "peso", "sumando", "prefijos_validos", "maximos", "coste_medio_por_10_a_9"))
        for h, n, w, e, c in extremas(max(a.literal, max(a.alturas))):
            firmes = unicos = ""
            if h <= a.literal:
                firmes, valor, quien, unicos = literal(h)
                exige((valor, quien, unicos) == (c, n, 1), h, n, c)
            if h <= a.literal or h in a.alturas:
                escribe((h, n, w, e, firmes, unicos, (ESCALA*c)//h))


if __name__ == "__main__":
    principal()
