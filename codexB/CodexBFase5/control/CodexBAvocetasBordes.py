"""Avocetas, R1387–1397. Bordes y encuentros en las primeras franjas.

Se usa T sobre positivos. Para la parte pequeña se recorren todos los
orígenes, incluida cada trayectoria ya derrotada. Para los pisos siguientes
se utiliza exclusivamente la cota inferior para el mínimo del CSV.
"""

import argparse
import csv
from pathlib import Path


def exige(b, *datos):
    if not b:
        raise ValueError(datos)


def bordes(hasta):
    """Devuelve B_m y q_m, a partir de m=0."""
    salida = [(0, 1)]
    potencia = 1
    q = 1
    for m in range(1, hasta + 1):
        dos = 1 << m
        if 3 * potencia < dos:
            potencia *= 3
        exige(potencia < dos <= 3 * potencia, "potencias", m)
        diferencia = dos - potencia
        valor = (dos - 1) // diferencia
        exige((valor - 1) * diferencia < potencia <= valor * diferencia,
              "cociente", m)
        q = max(q, valor)
        salida.append((q * m // 3, q))
    return salida


def paso(y):
    return (3 * y + 1 if y % 2 else y) // 2


def encuentro(n):
    """Igualdad explícita con el vecino inferior. Dos fechas independientes."""
    visitas = {}
    y = n - 1
    for j in range(1025):
        if y in visitas:
            break
        visitas[y] = j
        y = paso(y)
    y = n
    for k in range(1025):
        if y in visitas:
            return k, visitas[y], y
        y = paso(y)
    raise ValueError(("No resuelto con las fechas probadas", n))


def preguntas(tabla, h):
    limite = tabla[h][0] + h // 3
    valores = list(range(limite + 1))
    pesos = [0] * (limite + 1)
    maximos = {}
    for d in range(h):
        for x, y in enumerate(valores):
            oferta = (3**pesos[x] << (h - d), -x, d)
            if y not in maximos or oferta > maximos[y]:
                maximos[y] = oferta
        for n in range(max(2, tabla[d][0] + 1), tabla[d + 1][0] + 1):
            y = valores[n]
            if maximos[y][1:] == (-n, d):
                yield d, n, y, pesos[n], *encuentro(n)
        for x, y in enumerate(valores):
            pesos[x] += y % 2
            valores[x] = paso(y)


def evaluar(archivo, limite, hasta):
    with archivo.open(encoding="utf-8") as f:
        filas = list(csv.DictReader(f))
    exige(filas and not filas[-1]["minimo"] and int(filas[-1]["cantidad"]) == 0,
          "Se requiere un último piso vacío")
    minimos = [0]
    for j, fila in enumerate(filas, 1):
        v = int(fila["minimo"] or limite + 1)
        exige(int(fila["d"]) == j and minimos[-1] <= v <= limite + 1, "piso", j)
        minimos.append(v)
    exige(hasta >= len(filas), "altura insuficiente")
    tabla = bordes(hasta + 1)
    h = max((d for d in range(len(filas)) if minimos[d] <= tabla[d + 1][0]),
            default=-1) + 1
    print("Último piso medido", len(filas), "mínimo al menos", minimos[-1])
    print("Extremo de la parte directa", h, tabla[h][0])
    total = 0
    print("d n salida peso fecha_n fecha_vecino encuentro")
    for a in preguntas(tabla, h):
        print(*a)
        total += 1
    print("Preguntas verificadas", total)
    pos = h
    while pos < hasta and tabla[pos + 1][0] < minimos[-1]:
        exige(tabla[pos + 1][0] < minimos[min(pos, len(filas))], "salto", pos)
        pos += 1
    print("Pisos vacíos acreditados", h, pos - 1, "total", pos - h)
    print("Último borde incluido", pos, *tabla[pos])
    if pos < hasta:
        print("Primer piso sin certificar por este límite", pos, "borde siguiente",
              *tabla[pos + 1])
    for j in (h, len(filas)):
        print("Mínimo (o cota inferior)", j, minimos[j], "borde", tabla[j][0])


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tabla", type=Path, required=True)
    p.add_argument("--limite", type=int, required=True)
    p.add_argument("--hasta", type=int, required=True)
    a = p.parse_args()
    evaluar(a.tabla, a.limite, a.hasta)
