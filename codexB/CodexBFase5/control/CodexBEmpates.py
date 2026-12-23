"""Primer empate en el precio inverso. Dos algoritmos sobre palabras y
un control adicional por recorridos reales. Solo se cuentan clases modulares.
"""

import argparse
import csv
import sys
from collections import defaultdict


def todas(d):
    palabras = [(0, 0)]
    for i in range(d):
        palabras += [(3*a + 2**i, w+1) for a, w in palabras]
    return palabras


def modulos(palabras, d):
    potencias = [3**i for i in range(d+1)]
    maximos = {}
    comunes = defaultdict(list)
    for a, w in palabras:
        clave = w, a % potencias[w]
        maximos[clave] = max(maximos.get(clave, 0), a)
        comunes[a].append(w)
    candidatos = []
    for a, ws in comunes.items():
        if len(ws) < 2:
            continue
        assert len(set(ws)) == len(ws)
        w = sorted(ws)[1]
        # Si hay empate óptimo, existe en particular para los dos pesos
        # menores. Todo intercepto más alto válido en la clase completa
        # del segundo peso lo impediría.
        if not any(maximos.get((i, a % potencias[i]), 0) > a for i in range(w+1)):
            candidatos.append((a, sorted(ws)))
    return sorted(candidatos)


def por_tritos(d):
    # Por recursión inversa, el coeficiente de 2^d en la congruencia se
    # cancela en cada comparación. Se visita solo el árbol con datos.
    tritos = {}
    for mascara in range(1 << d):
        potencia = 1
        valor = 0
        peso = 0
        for j in range(d-1, -1, -1):
            if mascara & (1 << j):
                valor += (1 << j) * potencia
                potencia *= 3
                peso += 1
        rama, z = tritos, valor
        for _ in range(peso):
            z, r = divmod(z, 3)
            rama = rama.setdefault(r, {})
        rama[-1] = max(rama.get(-1, -1), valor)
    salida = {}

    def bajar(nodo, altura, mejor, indice):
        dato = nodo.get(-1, -1)
        if dato > mejor:
            mejor, indice = dato, altura
        elif dato == mejor and dato >= 0:
            salida.setdefault(dato, [indice]).append(altura)
        for r in range(3):
            if r in nodo:
                bajar(nodo[r], altura+1, mejor, indice)

    bajar(tritos, 0, -1, 0)
    return sorted(salida.items())


def inversa(d, y):
    nivel = [(y, 0)]
    for _ in range(d):
        pares = [(2*z, w) for z, w in nivel]
        impares = [((2*z-1)//3, w+1) for z, w in nivel if z % 3 == 2]
        nivel = pares + impares
    return sorted((3**w*x, x, w) for x, w in nivel)


def recorre(d, x):
    p = 1
    for _ in range(d):
        if x & 1:
            p *= 3
            x = (3*x+1) >> 1
        else:
            x >>= 1
    return x, p


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, default=16)
    a = p.parse_args()
    if not __debug__ or not 1 <= a.hasta <= 16:
        raise ValueError("El control se refiere a los relojes de 1 a 16")
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow(["d", "palabras", "interceptos_repetidos", "candidatos", "intercepto",
                "peso_menor", "peso_mayor", "destino_base"])
    for d in range(1, a.hasta + 1):
        palabras = todas(d)
        rep = sum(len(t) > 1 for t in grupos(palabras).values())
        primero = modulos(palabras, d)
        assert primero == por_tritos(d)
        if d < 16:
            assert not primero
            w.writerow([d, len(palabras), rep, 0, "", "", "", ""])
            continue
        assert primero == [(105071, [9, 10])]
        y = 105071 * pow(2**d, -1, 3**10) % 3**10
        assert y == 7535
        # Cualquier competidor en cualquier extensión sobre diez tritos
        # debe satisfacer esta congruencia necesaria.
        posibles = [(b, i) for b, i in palabras if (2**d*y-b) % 3**min(i, 10) == 0]
        assert sorted((b, i) for b, i in posibles if b >= 105071) == [(105071, 9), (105071, 10)]
        for v in (0, 1, 2, 3, 728, 729, 997):
            x = 8361 + 2**16 * v
            u = y + 3**10 * v
            s = 3**10 * x
            assert recorre(16, x) == (u, 3**10)
            assert recorre(16, 3*x) == (u, 3**9)
            assert recorre(15, x)[0] == 2*u == 3*recorre(15, 3*x)[0]+1
            lista = inversa(16, u)
            assert lista[:2] == [(s, x, 10), (s, 3*x, 9)] and lista[2][0] > s
        print("Palabras compatibles en algún levantamiento de la clase", len(posibles),
              file=sys.stderr)
        w.writerow([d, len(palabras), rep, 1, 105071, 9, 10, y])


def grupos(palabras):
    mismos = defaultdict(list)
    for b, w in palabras:
        mismos[b].append(w)
    return mismos


if __name__ == "__main__":
    principal()
