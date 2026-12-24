"""Contraste entero del primer socio para el atajo T en los naturales.

A n, y y un plazo K les asigna la primera hora k <= K con T^k(x) = y
para algún x < n, incluyendo todos los x de esa hora. Se admite el cero.
La lista de R1841 basta para esa pregunta. No enumera horas posteriores.
La opción de control incluye los destinos vistos y un intervalo sin sesgo.
"""

import argparse
import csv
from pathlib import Path


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def literal(n, y, plazo):
    """Traducción directa de R1841 y R1842 con divisiones naturales."""
    for k in range(plazo+1):
        if k == 0:
            v = y
        elif n < k:
            v = n-1
        else:
            a = (2**k)*y
            cociente = 3*a//(2*n-1)
            b = 0
            while 3**(b+1) <= cociente:
                b += 1
            v = a//(3**b)
        aciertos = set()
        for j in range(k//12+1):
            x = v if k < 2 else max(0, 4*((v+1)//4)-1-4*j)
            if x >= n:
                continue
            z = x
            for _ in range(k):
                z = paso(z)
            if z == y:
                aciertos.add(x)
        if aciertos:
            return k, sorted(aciertos)
    return None


def primero(n, y, plazo):
    """R1837–1842 con recortes necesarios para una primera llegada."""
    if y < n:
        return 0, [y]
    # Desde un múltiplo de tres sólo se puede retroceder duplicando.
    if y % 3 == 0:
        return None
    a, p, b = y, 1, 0
    while (2*n-1)*p <= a:
        p *= 3
        b += 1
    for k in range(1, plazo+1):
        piso, v = (2*n+1)//3, n-1
        if k <= n:
            a *= 2
            if (2*n-1)*p <= a:
                p *= 3
                b += 1
            if b > k:
                continue
            # 3*a <= p*(3*x+b) y p*x <= a.
            piso = max(piso, (3*a-b*p+3*p-1)//(3*p))
            v = min(v, a//p)
        salto = 2 if k == 1 else 4
        aciertos = []
        for x in range(piso+(-1-piso) % salto, v+1, salto):
            z = x
            for _ in range(k):
                z = paso(z)
                if z < n:
                    break
            if z == y:
                aciertos.append(x)
        if aciertos:
            return k, aciertos
    return None


def esquinas(n, propio, rival, buscar=primero):
    """Para cada d sólo interesa mejorar la mejor hora anterior."""
    y = n
    pares = []
    for d in range(propio+1):
        respuesta = buscar(n, y, rival)
        if respuesta is not None:
            k, _ = respuesta
            pares.append((d, k))
            if k == 0:
                break
            rival = k-1
        y = paso(y)
    return " ".join(f"{d}/{k}" for d, k in pares)


def directo(n, plazo):
    """Referencia independiente que propaga cada menor a todas las horas."""
    vistos = {}
    for x in range(n):
        z = x
        for k in range(plazo+1):
            if z not in vistos or k < vistos[z][0]:
                vistos[z] = k, [x]
            elif k == vistos[z][0]:
                vistos[z][1].append(x)
            z = (3*z+1) >> 1 if z & 1 else z >> 1
    return vistos


def inverso(n, y, plazo):
    """Segundo control con ambas ramas inversas, incluso para n enorme."""
    capa = {y}
    for k in range(plazo+1):
        buenos = sorted(x for x in capa if x < n)
        if buenos:
            return k, buenos
        capa = {z*2 for z in capa} | {(2*z-1)//3 for z in capa if z % 3 == 2}
    return None


def exige(esperado, valor, dato):
    if esperado != valor:
        raise ArithmeticError((dato, esperado, valor))


def control(origenes, destinos, plazo):
    casos = presentes = empates = largos = maximo = 0
    for n in range(1, origenes+1):
        vistos = directo(n, plazo)
        for y in sorted(set(vistos) | set(range(destinos+1))):
            esperado = vistos.get(y)
            exige(esperado, literal(n, y, plazo), ("literal", n, y))
            exige(esperado, primero(n, y, plazo), ("primero", n, y))
            casos += 1
            if esperado:
                k, socios = esperado
                presentes += 1
                empates += int(len(socios) > 1)
                largos += int(k > n)
                maximo = max(maximo, k)
    return casos, presentes, empates, largos, maximo


def filas(entrada, bits, ventana, inversa):
    with (entrada/"CodexBAvocetasSeisEsquinas.csv").open(encoding="utf-8") as f:
        seis = {int(fila["primero"]): fila["pares"] for fila in csv.DictReader(f)}
    exige(8, len(seis), "censo")
    with (entrada/"CodexBAvocetasRepeticion.csv").open(encoding="utf-8") as f:
        for fila in csv.DictReader(f):
            n, base, paso_base = (int(fila[c]) for c in ("origen", "base", "paso"))
            esperado = seis.pop(n)
            exige(esperado, fila["esquinas"], n)
            for indice, origen in [("original", n)] + (
                    [(f"2^{bits}", base+(paso_base << bits))] if paso_base else []):
                pares = esquinas(origen, ventana, ventana)
                exige(esperado, pares, (n, indice))
                pares_cortos = esquinas(origen, ventana, inversa, inverso)
                exige(pares_cortos, esquinas(origen, ventana, inversa), (n, indice, "inversa"))
                yield n, indice, origen.bit_length(), ventana, inversa, pares, pares_cortos
    exige({}, seis, "faltan filas")


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    for nombre in ("origenes", "destinos", "reloj", "bits", "ventana", "inversa"):
        p.add_argument("--"+nombre, type=int, required=True)
    p.add_argument("--entrada", type=Path, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    if min(a.origenes, a.destinos, a.reloj, a.bits, a.inversa) < 1 or a.ventana < max(118, a.inversa):
        p.error("Se requieren parámetros positivos y ventana >= max(118, inversa)")
    print("casos, presentes, empates, k>n, máximo k",
          control(a.origenes, a.destinos, a.reloj))
    datos = list(filas(a.entrada, a.bits, a.ventana, a.inversa))
    print("filas, máximo de bits", len(datos), max(fila[2] for fila in datos))
    with a.salida.open("w", encoding="utf-8", newline="") as f:
        salida = csv.writer(f, lineterminator="\n")
        salida.writerow(("origen", "indice", "bits", "ventana", "inversa", "pares", "pares_inversa"))
        salida.writerows(datos)


if __name__ == "__main__":
    principal()
