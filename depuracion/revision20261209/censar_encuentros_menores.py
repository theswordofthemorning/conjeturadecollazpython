"""Cuenta, en densidad natural, los múltiplos de tres que sobreviven a los encuentros."""

import argparse
from collections import defaultdict
from fractions import Fraction

from cotejar_brecha import paso


def mejores_palabras(b):
    # En cada residuo de la imagen, la mayor pendiente directa da la menor
    # preimagen para imágenes grandes. A empate se elige el mayor aditivo.
    modulo = 3**b
    longitud = modulo.bit_length() - 1
    mejores = [(0, 0, 0)] * modulo
    palabras = [(0, 0)]
    for j in range(1, longitud + 1):
        nuevas = []
        for s, aditivo in palabras:
            for e in (0, 1):
                h = s + e
                if h > b:
                    continue
                termino = aditivo if e == 0 else 3*aditivo + 2**(j-1)
                nuevas.append((h, termino))
                potencia = 3**h
                if potencia <= 2**j:
                    continue
                resto = termino * pow(2**j, -1, potencia) % potencia
                for r in range(resto, modulo, potencia):
                    previo, k, mayor = mejores[r]
                    izq, der = potencia * 2**k, 3**previo * 2**j
                    if izq > der or (izq == der and termino > mayor):
                        mejores[r] = h, j, termino
        palabras = nuevas
    return mejores, longitud


def contar(b, plazo, residuos=None):
    modulo = 3**b
    inverso = pow(2, -1, modulo)
    mejores, corte = mejores_palabras(b)
    if residuos is None:
        residuos = {r: 1 for r in range(0, modulo, 3)}
    assert all(mejores[r] == (0, 0, 0) for r in residuos)
    estados = {(0, r, 0): cantidad for r, cantidad in residuos.items()}
    totales = [sum(residuos.values())]
    potencias = [3**i for i in range(max(plazo, b) + 1)]
    for j in range(1, plazo + 1):
        siguientes = defaultdict(int)
        admisible = []
        for s in range(j + 1):
            fila = []
            for h, k, mayor in mejores:
                diferencia = potencias[s] * 2**k - potencias[h] * 2**j
                fila.append((diferencia > 0, diferencia == 0, mayor))
            admisible.append(fila)
        for (s, r, aditivo), cantidad in estados.items():
            for e in (0, 1):
                h = s + e
                if potencias[h] < 2**j:
                    continue
                nr = ((3*r + 1 if e else r) * inverso) % modulo
                pasa, empate, mayor = admisible[h][nr]
                if not pasa and not empate:
                    continue
                termino = (3*aditivo + 2**(j-1) if e else aditivo) if j <= corte else 0
                if empate and mayor > termino:
                    continue
                siguientes[h, nr, termino if j < corte else 0] += cantidad
        estados = siguientes
        totales.append(sum(estados.values()))
    return totales


def menor_fisico(y, m, b, longitud):
    # Árbol inverso, sin ordenar pendientes ni usar la tabla de congruencias.
    pendientes = [(y, 0, 0)]
    while pendientes:
        actual, impares, j = pendientes.pop()
        if 0 < actual < m:
            return True
        if j < longitud:
            pendientes.append((2*actual, impares, j+1))
            if impares < b and actual % 3 == 2:
                pendientes.append(((2*actual-1)//3, impares+1, j+1))
    return False


def cotejo_fisico(b, plazo, esperados):
    periodo = 3**b * 2**plazo
    longitud = (3**b).bit_length()
    # Por encima de todas las posibles fronteras de las comparaciones afines.
    desde = periodo * (5 + 2**longitud * 3**plazo + 2**plazo * 3**longitud)
    totales = [0] * (plazo+1)
    for m in range(desde, desde+periodo, 3):
        y = m
        for j in range(plazo+1):
            if y < m or menor_fisico(y, m, b, longitud):
                break
            totales[j] += 1
            y = paso(y)
    assert totales == [v * 2**(plazo-j) for j, v in enumerate(esperados[:plazo+1])]


def barrera(plazo):
    estados = {0: 1}
    conteos = [1]
    for j in range(1, plazo + 1):
        estados = {h: estados.get(h, 0) + estados.get(h-1, 0)
                   for h in range(j+1) if 3**h > 2**j}
        conteos.append(sum(estados.values()))
    return conteos


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--impares", required=True, type=int)
    opciones.add_argument("--plazo", required=True, type=int)
    opciones.add_argument("--cotejo", required=True, type=int)
    args = opciones.parse_args()
    if args.impares < 1 or not 0 <= args.cotejo <= args.plazo:
        opciones.error("Se requiere b≥1 y 0≤cotejo≤plazo.")
    totales = contar(args.impares, args.plazo)
    cotejo_fisico(args.impares, args.cotejo, totales)
    descenso = barrera(args.plazo)
    ganancia = [3**(args.impares-1)*v-u for v,u in zip(descenso,totales)]
    for j in sorted({0,6,12,24,32,37,64,122,330,args.plazo}):
        if j <= args.plazo:
            print("b",args.impares,"t",j,"extra",ganancia[j],"sobreviven",totales[j])
    if args.impares == 1:
        mejor = max(range(args.plazo+1), key=lambda j: Fraction(ganancia[j], 2**j))
        print("prefijo con mejor cota uniforme entre los estudiados", mejor,
              Fraction(ganancia[mejor], 2**mejor))
