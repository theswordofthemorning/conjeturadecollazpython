"""Avocetas. Dos conjuntos para las excepciones de peso.

Se comprueba el código con palabras de paridad de T, se contrasta con
una cuenta por saldo y se calcula el borde de los dos relojes. La lectura
del coeficiente usa el control de intervalos de la misma carpeta.
"""

import argparse
import csv
import runpy
from collections import defaultdict
from fractions import Fraction
from itertools import accumulate
from math import comb
from pathlib import Path


def exige(h, *datos):
    if not h:
        raise ArithmeticError(datos)


def opciones(p, k):
    return sum(comb(p, s)*comb(k-s, s) for s in range(k//2+1))


def paridades(n, d):
    palabra = []
    for _ in range(d):
        palabra.append(n % 2)
        n = (3*n+1 if n % 2 else n)//2
    return tuple(palabra)


def codifica(x, y):
    saldo = rango = gasto = 0
    abren, cierran = set(), set()
    for i, (a, b) in enumerate(zip(x, y, strict=True)):
        if not a and b:
            abren.add(i)
        if a and saldo:
            if not b:
                cierran.add(rango)
            rango += 1
        saldo += b-a
        if saldo < 0:
            return None
        if saldo:
            gasto += 2-a
    cierran.update(range(rango, rango+saldo))
    s = len(abren)
    exige(s == len(cierran) and 2*s <= gasto and rango+saldo <= gasto-s)
    exige(all(0 <= j < gasto-s for j in cierran))
    return gasto, abren, cierran


def decodifica(x, abren, cierran):
    rango = saldo = 0
    y = []
    for i, a in enumerate(x):
        if not a:
            b = int(i in abren)
        elif not saldo:
            b = 1
        else:
            b = int(rango not in cierran)
            rango += 1
        saldo += b-a
        y.append(b)
    return tuple(y)


def por_saldo(x, limite):
    # Independiente del código. Cada posición tiene dos prolongaciones
    # y sólo se agrupan por saldo al terminar y fichas gastadas.
    estados = {(0, 0): 1}
    for a in x:
        nuevos = defaultdict(int)
        for (e, k), total in estados.items():
            for f in (e-a, e-a+1):
                coste = k + ((2-a) if f > 0 else 0)
                if f >= 0 and coste <= limite:
                    nuevos[f, coste] += total
        estados = nuevos
    cuenta = [0]*(limite+1)
    for (_, k), total in estados.items():
        cuenta[k] += total
    return list(accumulate(cuenta))


def comprueba(x, cuenta):
    p = x.count(0)
    for k, numero in enumerate(cuenta):
        exige(numero <= opciones(p, k), x, k, numero)
    if len(cuenta) > 2:
        # Una sola apertura que se cierra de inmediato o queda al final.
        sitios = sum(not a and b for a, b in zip(x, x[1:]+(1,)))
        exige(cuenta[2] == 1+sitios, x)


def literal(largo):
    salidas = []
    for d in range(largo+1):
        palabras = [paridades(n, d) for n in range(1 << d)]
        exige(len(set(palabras)) == 1 << d)
        total = 0
        for x in palabras:
            filas = [0]*(2*d+1)
            for y in palabras:
                codigo = codifica(x, y)
                if codigo is not None:
                    k, a, b = codigo
                    exige(decodifica(x, a, b) == y, x, y)
                    filas[k] += 1
                    total += 1
            tabla = list(accumulate(filas))
            exige(tabla == por_saldo(x, 2*d))
            comprueba(x, tabla)
        # Reflejar hasta el primer saldo -1 resta de los caminos con
        # saldo final e los que llegan al saldo e+2 sin restricciones.
        exige(total == comb(2*d+1, d), "reflexion", d)
        salidas.append((d, 1 << (2*d), total))
    return salidas


def minimo(d):
    r = 0
    while 3**r < 1 << d:
        r += 1
    return r


def guias(l):
    # Fases 1/3 < r <= 1. El i-ésimo peso cambia al superar
    # 3^(m_i-1)/2^i. El extremo derecho pertenece al tramo de la izquierda.
    cortes = [Fraction(3**(minimo(i)-1), 1 << i) for i in range(1, l+1)]
    exige(len(set(cortes)) == l and all(Fraction(1, 3) < u < 1 for u in cortes))
    for r in sorted(cortes+[Fraction(1)]):
        pesos = [0]
        for i in range(1, l+1):
            w = pesos[-1]
            if 3**w*r.denominator < (1 << i)*r.numerator:
                w += 1
            exige(w == minimo(i)-int(r <= cortes[i-1]))
            pesos.append(w)
        yield tuple(b-a for a, b in zip(pesos, pesos[1:]))


def calcula(l, k):
    p = l+1-minimo(l)
    palabras = list(guias(l))
    exige(len(set(palabras)) == l+1)
    exige(max(x.count(0) for x in palabras) == p)
    totales = []
    for x in palabras:
        cuenta = por_saldo(x, k)
        comprueba(x, cuenta)
        totales.append(cuenta)
    return [(l, p, i, min(fila), max(fila), sum(fila), opciones(p, i))
            for i, fila in enumerate(zip(*totales, strict=True))]


def borde(h, l, g, q, r):
    b = l+g
    return (q*((13662*b-5000*g)*h+135000*b+5000*r)-1)//(90000*b)


def compara(cotas, l, maximo, n, directo):
    def lectura(h, g, r):
        if not h:
            return True, 0, 0, 0
        _, _, _, _, q, t, _, reducido, _ = cotas(h, l)
        m = max(q, t)
        z = borde(h, l, g, m, r)
        y = 3*reducido+h+1
        return z <= n and y <= 1 << l, z, y, m
    suma = 0
    for g in range(1, maximo+1):
        suma += opciones(l+1-minimo(l), g-1)
        r = (l+2)*g+(l+1)*suma
        i, j = 0, 1
        while lectura(j, g, r)[0]:
            i, j = j, j*2
        while i+1 < j:
            h = (i+j)//2
            if lectura(h, g, r)[0]:
                i = h
            else:
                j = h
        for h in (i, j):
            cabe, z, y, q = lectura(h, g, r)
            exige(cabe == (h == i))
            if h and directo:
                datos = cotas(h, l, directo)
                exige(q == max(datos[4:6]))
            yield l, g, suma, r, h, q, z, y, int(cabe)


def escribe(ruta, cabecera, datos):
    with ruta.open("w", encoding="ascii", newline="") as f:
        w = csv.writer(f, lineterminator="\n")
        w.writerow(cabecera.split())
        w.writerows(datos)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--literal", type=int, required=True)
    p.add_argument("--largos", type=int, nargs="+", required=True)
    p.add_argument("--cobro", type=int, required=True)
    p.add_argument("--tramo", type=int, required=True)
    p.add_argument("--directo", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    exige(a.literal >= 0 and a.cobro > 0 and a.directo >= 0 and a.tramo > 0)
    exige(min(a.largos) > 0 and len(set(a.largos)) == len(a.largos))
    ruta = Path(__file__).with_name("CodexBAvocetasSaltos.py")
    cotas = runpy.run_path(str(ruta))["cotas"]
    salida = a.salida
    salida.mkdir(parents=True, exist_ok=False)
    escribe(salida/"literal.csv", "largo parejas admisibles", literal(a.literal))
    escribe(salida/"guias.csv", "largo pausas presupuesto minimo maximo suma cota_unitaria",
            (fila for l in a.largos for fila in calcula(l, a.cobro-1)))
    escribe(salida/"bordes.csv", "largo cobro suma reserva_total lado coef borde altura_max cabe",
            (fila for l in a.largos for fila in compara(cotas, l, a.cobro, a.tramo, a.directo)))


if __name__ == "__main__":
    principal()
