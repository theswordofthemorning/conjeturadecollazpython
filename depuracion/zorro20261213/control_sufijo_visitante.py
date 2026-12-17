"""Contraste finito de las fibras de aditivos y de la ley de sufijos de T."""

import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from math import comb


def imagen(x, n):
    peso = 0
    for _ in range(n):
        if x % 2:
            x = (3 * x + 1) // 2
            peso += 1
        else:
            x //= 2
    return x, peso


def buscar_inverso(x, tope, largo):
    # Toda mejora sobre la identidad tiene longitud ≤⌊log₂(3^tope)⌋.
    mejor = (Fraction(1), 0, 0)
    pendientes = [(x, 0, 0)]
    while pendientes:
        y, r, j = pendientes.pop()
        ganancia = Fraction(3 ** r, 2 ** j)
        if ganancia > mejor[0]:
            mejor = (ganancia, r, j)
        if j < largo and r < tope:
            pendientes.append((2 * y, r, j + 1))
            if y % 3 == 2:
                pendientes.append(((2 * y - 1) // 3, r + 1, j + 1))
    return mejor


def tablas(tope):
    # La segunda implementación recorre las palabras directas desde enteros.
    todas = [[(Fraction(1), 0, 0)] * 3 ** b for b in range(tope + 1)]
    for j in range(1, (3 ** tope).bit_length()):
        for x in range(1, 2 ** j + 1):
            y, r = imagen(x, j)
            if r > tope or 3 ** r <= 2 ** j:
                continue
            valor = (Fraction(3 ** r, 2 ** j), r, j)
            for b in range(r, tope + 1):
                for residuo in range(y % 3 ** r, 3 ** b, 3 ** r):
                    todas[b][residuo] = max(todas[b][residuo], valor)
    for b, fila in enumerate(todas):
        for y, valor in enumerate(fila):
            assert valor == buscar_inverso(y or 3 ** b, b, (3 ** b).bit_length() - 1)
    print("Máximos contrastados en dos sentidos", sum(map(len, todas)))
    return todas


def fibras(todas, largo):
    grado = len(todas) - 1
    grupos = defaultdict(set)
    probadas = 0
    for k in range(1, largo + 1):
        for x in range(1, 2 ** k, 2):
            y, r = imagen(x, k)
            if r > grado:
                continue
            g, s, l = todas[r][y % 3 ** r]
            if s != r:
                continue
            # Este sufijo empieza por el último impar que se necesitaba al
            # leer hacia atrás. La máxima ganancia usa exactamente r impares.
            assert l <= k and 3 ** r == g * 2 ** l
            aditivo = 2 ** k * y - 3 ** r * x
            codigo = aditivo // 3 ** r
            assert 0 <= 3 * codigo <= r * 2 ** (k - l)
            grupo = grupos[k, r, l, y % 3 ** r]
            assert codigo not in grupo
            grupo.add(codigo)
            probadas += 1
    for (k, r, l, _), grupo in grupos.items():
        assert len(grupo) <= 1 + r * 2 ** (k - l) // 3
    print("Sufijos, fibras y multiplicidad mayor",
          probadas, len(grupos), max(map(len, grupos.values()), default=0))


def masa(todas, largo, p, umbral):
    q = 1 - p
    grado = len(todas) - 1
    denominador = p.denominator ** largo
    por_nivel = Counter()
    validas = 0
    for x in range(1, 2 ** largo + 1):
        y, peso = imagen(x, largo)
        if peso < grado:
            continue
        parte = p.numerator ** peso * q.numerator ** (largo - peso)
        validas += parte
        g, r, l = todas[grado][y % 3 ** grado]
        if g >= umbral:
            por_nivel[r, l] += parte
    assert validas == sum(comb(largo, i) * p.numerator ** i * q.numerator ** (largo - i)
                          for i in range(grado, largo + 1))
    for (r, l), total in por_nivel.items():
        cota = comb(l, r) * p ** r * q ** (l - r)
        cota *= sum((1 + r * 2 ** d // 3) * q ** d for d in range(largo - l + 1))
        assert Fraction(total, denominador) <= cota
    print(f"Longitud {largo}, grado {grado}, p={p}, umbral {umbral}")
    print("Masa con suficientes impares", Fraction(validas, denominador))
    print("Masa conjunta sobre el umbral", Fraction(sum(por_nivel.values()), denominador))
    print("Parejas de peso y longitud verificadas", len(por_nivel))


def concordancias(tope):
    # Igualdad de las siguientes m paridades de x=3^j y+c e y.
    # Los restos sobre las trayectorias se obtienen por iteración física.
    casos = 0
    for m in range(1, tope + 1):
        for j in range(1, 7):
            for c in (-37, -8, -1, 0, 1, 2, 8, 37):
                buenas = 0
                for y in range(16, 16 + 2 ** m):
                    u = 3 ** j * y + c
                    v = y
                    for _ in range(m):
                        if u % 2 != v % 2:
                            break
                        u, v = imagen(u, 1)[0], imagen(v, 1)[0]
                    else:
                        buenas += 1
                assert buenas <= 3 ** j - 1
                casos += 1
    print("Casos de concordancia", casos)


def capa(n, s, peso, p):
    """Control físico de las pérdidas al fijar el peso de los n bits libres."""
    q = 1 - p
    modulo = 2 ** (s + 30)
    base = (-2 ** s * pow(3 ** s, -1, modulo) - 8) * pow(9, -1, modulo) % modulo
    poblacion = comb(n, peso)
    factor = max(Fraction(comb(n - n // 2, peso - j), poblacion) /
                 (p ** j * q ** (n // 2 - j)) for j in range(n // 2 + 1)
                 if 0 <= peso - j <= n - n // 2)
    vistos = set()
    antes = tarde = masa_antes = cuantos = 0
    for m in range(2 ** n):
        t = base + m * modulo
        z = 9 * t + 8
        x, wx = imagen(9 * t + 7, s + 30)
        assert wx == s + 29
        bits = []
        for _ in range(n):
            bits.append(x % 2)
            x = (3 * x + 1) // 2 if x % 2 else x // 2
        vistos.add(tuple(bits))
        w = sum(bits)
        if w == peso:
            cuantos += 1
        y, wy = imagen(81 * t + 64, s + 30)
        comparaciones = [(y, wx - 2 - wy)]
        for d in range(s - 6):
            k = 3 ** d * z // 2 ** (d + 1) - 1
            y, wy = imagen(81 * k + 64, s - d - 1 + 30)
            comparaciones.append((y, wx - d - 4 - wy))
        primero = n + 1
        for y, j in comparaciones:
            assert j > 0
            for i, bit in enumerate(bits, 1):
                j += bit - y % 2
                if not j:
                    primero = min(primero, i)
                    break
                y = (3 * y + 1) // 2 if y % 2 else y // 2
        if primero <= n // 2:
            antes += w == peso
            masa_antes += p.numerator ** w * q.numerator ** (n - w)
        elif primero <= n:
            tarde += w == peso
    assert len(vistos) == 2 ** n and cuantos == poblacion
    masa = Fraction(masa_antes, p.denominator ** n)
    assert Fraction(antes, poblacion) <= factor * masa
    print(f"Capa de peso {peso} en {n} bits libres, s={s}, palabras={cuantos}")
    print(f"Primer cero antes o en la mitad={antes}, después={tarde}, "
          f"sin cero={poblacion - antes - tarde}")
    print("Factor máximo de cambio en media palabra", factor)
    print("Masa sin condicionar del primer cero hasta la mitad", masa)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--longitud", type=int, required=True)
    opciones.add_argument("--grado", type=int, required=True)
    opciones.add_argument("--sesgo", type=int, nargs=2, required=True)
    opciones.add_argument("--umbral", type=int, required=True)
    opciones.add_argument("--paridades", type=int, required=True)
    opciones.add_argument("--capa", type=int, nargs=2, required=True)
    arg = opciones.parse_args()
    ley = Fraction(*arg.sesgo)
    assert 0 < arg.grado <= arg.longitud and 0 < arg.paridades
    assert Fraction(1, 2) < ley <= Fraction(5, 8) and arg.umbral > 1
    lista = tablas(arg.grado)
    fibras(lista, arg.longitud)
    masa(lista, arg.longitud, ley, arg.umbral)
    concordancias(arg.paridades)
    assert arg.capa[0] >= 7 and 0 <= arg.capa[1] <= arg.longitud
    capa(arg.longitud, *arg.capa, ley)
