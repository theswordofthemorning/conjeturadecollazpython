"""Verificación independiente de la tabla a fecha 16.

Se invierte un paso a la vez. Sólo se recorta por precio imposible
o por longitud. El coste cuadrático se obtiene deteniendo una marcha de
pesos 1/4 y 3/4 en el primer cruce, sin usar la recurrencia de presion.py.
"""

import argparse
from collections import Counter
import csv
from fractions import Fraction
from functools import cache
import gzip
import json
from pathlib import Path


def exigir(condicion, datos):
    if not condicion:
        raise ValueError(datos)


def pasos(r):
    z, w = r, 0
    for _ in range(16):
        a = z & 1
        z = (z+a*(2*z+1)) >> 1
        w += a
    return z, w


def cuenta(r, z, w):
    # Los movimientos hacia atrás son z -> 2z y z -> (2z-1)/3.
    # Se detiene al entrar en un impar con peso p=w+2.
    c = [0]*8
    p = w+2
    vivos = [(z, 0)]
    base = (3**w)
    for j in range(1, 28):
        otros = []
        for y, a in vivos:
            if 27-j >= p-a:
                otros.append((2*y, a))
            v, resto = divmod(2*y-1, 3)
            if resto:
                continue
            if a+1 == p:
                exigir(j >= 20, ("centro por debajo", r, v, j))
                c[j-20] += 1
            else:
                otros.append((v, a+1))
        vivos = otros
        if j <= 19:
            for y, a in vivos:
                ventaja = base*2**j-65536*3**a
                exigir(ventaja > 0 or ventaja == 0 and y >= r, ("menor", r, j, y))
    exigir(not vivos, ("falta leer", r))
    return c


@cache
def masa(i):
    # Se imputa (precio inicial)^-2. A las ramas que ya pasaron
    # por debajo de 1 se les devuelve el exceso sobre el coste 1.
    vivos = Counter({0: 1})
    ajuste = Fraction()
    for d in range(1, 65):
        nuevos = Counter()
        for a, n in vivos.items():
            nuevos[a] += n
            p = a+1
            if 2**(i+d) <= 3**(p+2):
                ajuste += n*(Fraction(81*3**p, 4**(i+d))-Fraction(1, 3**p))
            else:
                nuevos[p] += n
        vivos = nuevos
    return Fraction(81, 4**i)-ajuste


@cache
def cota(j, a):
    r = Fraction(9, 2**j)**a
    # Se recupera la raíz dígito a dígito, de 1 a 12 decimales.
    superior = 1
    for d in range(1, 13):
        escala = 10**d
        superior *= 10
        while (superior-1)**20*r.denominator >= r.numerator*escala**20:
            superior -= 1
    return Fraction(superior, 10**12)


@cache
def recomputa(w, filas):
    l = Fraction(2**12, 9)
    u = (1/l**2)/(1-Fraction(1, 4))+Fraction(w+2, 6)/l/(1-Fraction(1, 2))
    v = cota(12, 29)/(1-Fraction(3, 8))+Fraction(w+2, 6)*cota(12, 9)/(1-Fraction(3, 4))
    for i, n in enumerate(filas, 4):
        u += n*masa(i)
        v += n*cota(i, 29)
    return u, v


def frac(fila):
    return Fraction(*map(int, fila["tope"]))


def verificar(evidencia, lote):
    with (evidencia/"minimos373.csv").open(encoding="utf-8", newline="") as f:
        pendientes = {int(a["padre"]) for a in csv.DictReader(f)}
    exigir(len(pendientes) == 6800, "lista de padres")
    # (1+sqrt(3))^20 < 2^29 por comparación de cuadrados.
    a, b = 1, 0
    for _ in range(20):
        a, b = a+3*b, a+b
    exigir(a < 2**29 and (2**29-a)**2 > 3*b*b, "inclinación")
    exigir(Fraction(3, 8)**20 > Fraction(1, 2**29) and
           Fraction(3, 4)**20 > Fraction(1, 2**9), "colas")
    peores = []
    with gzip.open(lote, "rt", encoding="utf-8") as f:
        for linea in f:
            caso, r, tipo, medidas = json.loads(linea)
            pendientes.remove(r)
            exigir(caso == "P"+str(r) and tipo == "padre", r)
            datos = {k: obj for m, k, ver, obj in medidas}
            z, w = pasos(r)
            c = cuenta(r, z, w)
            exigir(datos["centros16"] == {"z": z, "w": w, "cuentas": c}, ("centros", r, c))
            u, v = recomputa(w, tuple(c))
            exigir(u == frac(datos["coste16"]) and v == frac(datos["tasa16"]), ("costes", r))
            exigir(u < Fraction(2, 5) and v < Fraction(7, 4), ("frontera", r))
            peores.append((u, v, r))
    exigir(not pendientes, "faltan resultados")
    print("Verificados", len(peores), "padres con ambas cotas")
    for i in (0, 1):
        tope = max(fila[i] for fila in peores)
        print("Padres en el máximo", i, [r for *fila, r in peores if fila[i] == tope])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--evidencia", type=Path, required=True)
    p.add_argument("--lote", type=Path, required=True)
    args = p.parse_args()
    verificar(args.evidencia, args.lote)
