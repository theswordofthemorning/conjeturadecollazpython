"""Controles exactos acotados del mapa H, las cadenas y las ternas de Avocetas."""

import argparse
from collections import Counter
from itertools import product
from math import gcd


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def atajo(x):
    return x // 2 if x % 2 == 0 else (3 * x + 1) // 2


def indice(x):
    """Buscar la duplicación, sin tabla de restos."""
    for _ in range(6):
        if x % 9 == 8:
            return (x + 1) // 9
        x *= 2
    raise ValueError(("falta una unidad", x))


def flechas(limite):
    # módulo, primer argumento, pendiente de la salida, primera salida.
    leyes = [(2, 2, 3, 3), (8, 5, 3, 2), (64, 57, 1, 1), (16, 1, 12, 1),
             (32, 9, 3, 1), (64, 25, 12, 5), (4, 3, 12, 9)]
    arcos = {}
    for numero, (m, a, p, b) in enumerate(leyes, 1):
        for k, r in enumerate(range(a, limite + 1, m)):
            exige(r not in arcos, r, numero)
            arcos[r] = (numero, p * k + b)
    exige(len(arcos) == limite, "dominios", len(arcos))
    tipos = Counter()
    for r in range(1, limite + 1):
        x = 9 * r - 1
        exige(indice(x) == r, x)
        j, y = arcos[r]
        tipos[j] += 1
        if x % 64:
            while x % 2 == 0:
                x //= 2
            exige(indice(x) == r and indice(atajo(x)) == y and j != 3, x, y, j)
        else:
            exige(j == 3 and indice(x // 64) == y, x, y, j)
    print("R949-955. Entradas", limite, "por ley", *(tipos[j] for j in range(1, 8)))


def palabras(m):
    """Para cada palabra periódica se resuelve primero su ecuación afín."""
    d = 2 ** m - 1
    finales = set()
    vueltas = 0
    for palabra in product(range(3), repeat=m):
        v = sum(j << k for k, j in enumerate(palabra))
        g = gcd(v, d)
        a, b = v // g, d // g
        resto = b
        while resto % 3 == 0:
            resto //= 3
        if resto != 1 or not 0 < a < 2 * b:
            continue
        x = a
        for j in palabra:
            x, r = divmod(x + b * j, 2)
            exige(r == 0 and 0 < x < 2 * b and gcd(x, b) == 1, b, a, palabra)
        exige(a == x, b, a, palabra)
        finales.add((b, a))
        vueltas += 1
    previstos = {(1, 1)}
    b = 3
    while m % (2 * (b // 3)) == 0:
        previstos.update((b, a) for a in range(1, 2 * b) if a % 3)
        b *= 3
    exige(finales == previstos, m, finales ^ previstos)
    print(m, len(finales), vueltas)


def trios(b):
    """Leer las permutaciones sobre los bits, sin usar la fórmula de la pareja siguiente."""
    vistos = set()
    pares = []
    reglas = []
    z = 1
    while z not in vistos:
        vistos.add(z)
        a = z % b
        trio = (a, a + b, a + 2 * b)
        nuevo = [(y if y % 2 == 0 else y + 3 * b) // 2 for y in trio]
        v = min(nuevo)
        exige(sorted(nuevo) == [v, v + b, v + 2 * b], b, z)
        resultados = []
        for bits in product(range(2), repeat=3):
            siguiente = [bits[nuevo.index(y)] for y in sorted(nuevo)]
            distintos = [y for y, bit in zip(trio, bits) if bits.count(bit) == 1]
            if distintos != [z]:
                continue
            x = min((trio[i] for i in (0, 1) if bits[i] != bits[i + 1]),
                    key=lambda r: abs(r - b))
            exige(x == (z if 2 * z <= 3 * b else z - b), b, z, bits, x)
            y = sorted(nuevo)[siguiente.index(bits[trio.index(z)])]
            exige(2 * y % (3 * b) == z, z, y)
            resultados.append((x, y))
        exige(len(resultados) == 2 and resultados[0] == resultados[1], b, z, resultados)
        x, z = resultados[0]
        pares.append(x)
    exige(z == 1 and vistos == {i for i in range(1, 3 * b) if i % 3}, b, z)
    exige(set(pares) == {i for i in range(1, 2 * b) if i % 3}, b, "pares")
    for x, y in zip(pares, pares[1:] + pares[:1]):
        j, resto = divmod(2 * y - x, b)
        exige(resto == 0 and j in (0, 1, 2) and j % 2 == x % 2, b, x, y)
        reglas.append((2, 4, 3)[j])
    for p in (2, 3):
        d = len(reglas) // p
        exige(reglas != reglas[d:] + reglas[:d], b, p)
    print(b, len(vistos), len(set(pares)), *(reglas.count(v) for v in (2, 3, 4)))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--limite", type=int, default=131072)
    p.add_argument("--periodo", type=int, default=10)
    p.add_argument("--altura", type=int, default=9)
    opciones = p.parse_args()
    if opciones.limite < 64 or opciones.periodo < 1 or opciones.altura < 1:
        p.error("se requieren limite >= 64, periodo y altura positivos")
    flechas(opciones.limite)
    print("R942-944. Longitud, posiciones iniciales, palabras de ganancia con inicio marcado.")
    for m in range(1, opciones.periodo + 1):
        palabras(m)
    print("R967-976. B, posiciones, parejas distintas y usos de las reglas 2, 3 y 4.")
    for k in range(1, opciones.altura + 1):
        trios(3 ** k)
    print("Son recorridos formales. La activación real de un ciclo queda abierta.")


if __name__ == "__main__":
    main()
