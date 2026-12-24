"""Clases con coste a menos de 1/18 y a menos de 1/8 del máximo.

Compara las dos paridades finales predichas con todos los restos de
los largos pequeños. En los largos mayores sigue la recurrencia y
cuenta las pausas. Usa siempre T con división de los impares por dos.
"""

import argparse
import csv
from collections import Counter
from fractions import Fraction
from pathlib import Path


def exige(h, *datos):
    if not h:
        raise ArithmeticError(datos)


def paso(n):
    return n//2 if n%2 == 0 else (3*n+1)//2


def lectura(h, n):
    y = n
    p = 1
    for j in range(h):
        if p < (1 << j):
            return None
        p *= 1+2*(y%2)
        y = paso(y)
    return Fraction((y << h)-p*n, p)


def directo(h):
    cortes = {}
    for n in range(1 << h):
        c = lectura(h, n)
        if c is not None:
            cortes[n] = c
    maximo = max(cortes.values())
    cerca = {n: maximo-c for n, c in cortes.items() if maximo-c < Fraction(1, 18)}
    fuera = [c for c in cortes.values() if c+Fraction(1, 18) <= maximo]
    segundo = maximo-max(fuera) if fuera else ""
    octavo = {n: maximo-c for n, c in cortes.items() if maximo-c < Fraction(1, 8)}
    return cortes, cerca, segundo, octavo


def resto(j, n, y, p, bit):
    x = n
    if (y%2) != bit:
        x += 1 << j
        y += p
    return x, paso(y), (1+2*bit)*p


def mapa_octavo(h, a, cerca):
    palabra = []
    pesos = []
    y = a
    p = 1
    for j in range(h):
        palabra.append(y%2)
        pesos.append(Fraction(1 << j, p))
        p *= 1+2*(y%2)
        y = paso(y)
    otros = dict(cerca)
    for j, r in enumerate(pesos):
        if 8*r >= 3:
            continue
        bits = palabra.copy()
        if j+1 < h:
            exige(bits[j:j+2] == [0, 1])
            bits[j:j+2] = [1, 0]
        else:
            exige(bits[j] == 1)
            bits[j] = 0
        # Resuelve en el anillo binario la identidad del sumando.
        e = w = 0
        for i, impar in enumerate(bits):
            if impar:
                e = 3*e+(1 << i)
                w += 1
        n = -e*pow(3**w, -1, 1 << h)%(1 << h)
        exige(n not in otros)
        otros[n] = r/3
    return otros, min(pesos)/3


def clases(largo):
    n = y = 0
    p = 1
    for j in range(largo-1):
        pausa = (2 << j) < p
        exige((1 << j) <= p < (3 << j) and n < (1 << j), j, n, p)
        v = resto(j, n, y, p, int(not pausa))
        a, z, u = resto(j+1, *v, 1)
        maximo = Fraction((z << (j+2))-u*a, u)
        cerca = {a: Fraction(0)}
        if pausa:
            b, t, q = resto(j+1, *resto(j, n, y, p, 1), 1)
            perdida = Fraction(1 << j, 9*p)
            exige(Fraction(1, 27) < perdida < Fraction(1, 18))
            exige(maximo-Fraction((t << (j+2))-q*b, q) == perdida)
            exige((a-b)%(2 << j) == 1 << j)
            cerca[b] = perdida
        yield j+2, a, maximo, cerca
        n, y, p = v


def calendario(hasta):
    # Potencias actualizadas por multiplicación. No necesita calcular
    # los restos ni conservar las clases anteriores para saber si hay dos.
    p, w, pausas, antes = 1, 0, 0, None
    distancias = Counter()
    cambios = 0
    for j in range(max(hasta)-1):
        cambios += (8 << j) < 3*p
        doble = p > 2 << j
        if p < (2 << j):
            w += 1
            p *= 3
        else:
            pausas += 1
            if antes is not None:
                exige(j-antes in (2, 3))
                distancias[j-antes] += 1
            antes = j
        if j+2 in hasta:
            exige(w+pausas == j+1)
            exige((2 << j) < p < (6 << j))
            exige(distancias[2]+distancias[3] == max(pausas-1, 0))
            h = j+2
            total = cambios+int((8 << (j+1)) < 3*p)
            u, v = p, w
            tres = 0
            for i in range(h, h+3):
                if u < (1 << i):
                    u *= 3
                    v += 1
                exige((1 << i) < u < (3 << i))
                tres += v
            exige(total == 2*h+3-tres)
            yield h, j+1, w, pausas, distancias[2], distancias[3], total, 1+int(doble)+total


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--literal", type=int, required=True)
    p.add_argument("--continuar", type=int, required=True)
    p.add_argument("--alturas", type=int, nargs="+", required=True)
    p.add_argument("--casos", type=Path, required=True)
    p.add_argument("--cuentas", type=Path, required=True)
    a = p.parse_args()
    exige(2 <= a.literal <= a.continuar and min(a.alturas) >= 2)
    exige(a.casos.resolve() != a.cuentas.resolve())
    verificaciones = set(a.alturas) | set(range(2, a.literal+1))
    cuentas = {fila[0]: fila for fila in calendario(verificaciones)}
    with a.casos.open("w", encoding="ascii", newline="") as f:
        escribe = csv.writer(f, lineterminator="\n").writerow
        escribe(("altura", "validos", "maximo", "segunda", "perdida", "menor_perdida_fuera", "cerca_octavo"))
        for h, n, c, cerca in clases(a.continuar):
            otros = [x for x in cerca if x != n]
            cantidad = fuera = ""
            if h <= a.literal:
                cortes, predichos, fuera, octavo = directo(h)
                mapa, piso = mapa_octavo(h, n, cerca)
                exige(mapa == octavo and piso == fuera and len(mapa) == cuentas[h][-1], h)
                cantidad = len(cortes)
                exige(c == cortes[n] and cerca == predichos, h, n, cerca, predichos)
            if h <= a.literal or h in a.alturas:
                for x, v in cerca.items():
                    exige(lectura(h, x) == c-v, h, x)
                escribe((h, cantidad, n, otros[0] if otros else "",
                         cerca[otros[0]] if otros else "", fuera, cuentas[h][-1]))
    with a.cuentas.open("w", encoding="ascii", newline="") as f:
        escribe = csv.writer(f, lineterminator="\n").writerow
        escribe(("altura_hasta", "largos_desde_2", "una_clase", "dos_clases", "saltos_2", "saltos_3",
                 "cambios_al_ultimo_largo", "clases_octavo_al_ultimo_largo"))
        for h in sorted(set(a.alturas)):
            escribe(cuentas[h])


if __name__ == "__main__":
    principal()
