"""Conteo de clases binarias por primer encuentro equilibrado en −7."""

import argparse
from collections import Counter
from dirigir_siete import inicio, iterar


def generar(A):
    _, x = inicio(A, 1, 1)
    ramas = []
    for j in range(8):
        a, s = iterar(x, A+1)
        ramas.append((a, s+2*j))
        x = 9*x+2
    return ramas


def avanzar(rama, bit):
    a, s = rama
    valor = a + bit*15*3**s
    if valor%2:
        return (3*valor+1)//2, s+1
    return valor//2, s


def contar(A, B):
    estados = generar(A)
    # Duplicados con el mismo sitio y el mismo peso ajustado tienen el mismo futuro.
    pila = [(estados[0], frozenset(estados[1:]), 1)]
    exitos = Counter()
    while pila:
        origen, candidatos, i = pila.pop()
        if origen in candidatos:
            exitos[i] += 1
        else:
            posibles = [y for y in candidatos if abs(y[1]-origen[1]) <= B-i]
            if posibles and i < B:
                for bit in (0, 1):
                    hijos = frozenset(avanzar(y, bit) for y in posibles)
                    pila.append((avanzar(origen, bit), hijos, i+1))
    return exitos


def directo(A, B):
    # Evaluación independiente de las clases completas hasta el horizonte.
    _, x = inicio(A, 1, 1)
    cuenta = 0
    for k in range(2**(B-1)):
        n = x+15*(k << (A+1))
        final, peso = iterar(n, A+B)
        for j in range(1, 8):
            candidato = (9**j*(4*n+1)-1)//4
            a, s = iterar(candidato, A+B)
            if final == a and peso == s+2*j:
                cuenta += 1
                break
    return cuenta


def total(exitos, B):
    return sum(cantidad << (B-i) for i, cantidad in exitos.items() if i <= B)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--alturas", type=int, nargs="+", required=True)
    opciones.add_argument("--margen", type=int, required=True)
    opciones.add_argument("--control", type=int, required=True)
    args = opciones.parse_args()
    if not __debug__ or min(args.alturas) < 132 or not 1 <= args.control <= args.margen:
        opciones.error("Se requieren aserciones, A≥132 y 1≤control≤margen")
    B = args.margen
    print("A, B, éxitos, período, clases nuevas de longitud i-1 por margen i")
    for A in args.alturas:
        exitos = contar(A, B)
        assert total(exitos, args.control) == directo(A, args.control)
        assert total(exitos, B) <= 2**(B-1)
        print(A, B, total(exitos, B), 2**(B-1), sorted(exitos.items()))
