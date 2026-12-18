"""Umbrales de primera salida y de número de fuentes en redes pequeñas."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt


def t(x):
    return (x + (2*x + 1)*(x % 2)) // 2


def red(inicio, modulo, n, h, k):
    assert 1 <= inicio < modulo and inicio % 3
    ultima = inicio + modulo * (n-1)
    cubiertos = set()
    indices = list(range(inicio, ultima+1, modulo))
    w0 = 0
    while 3**(w0 + 1) <= 1 << k:
        w0 += 1
    for x in indices:
        y = x
        for _ in range(h+1):
            cubiertos.add(y)
            y = t(y)
    salidas = {t(y) for y in cubiertos} - cubiertos
    votos = Counter()
    for x in indices:
        y = x
        w = 0
        for i in range(k+1):
            if y not in cubiertos:
                if w <= w0:
                    votos[y] += 1
                break
            w += y % 2
            y = t(y)

    # El numerador e se calcula desde el destino. La entrada actual
    # satisface y=(3^r x+e)/2^d, sin prescribir el corte a priori.
    @lru_cache(maxsize=None)
    def techo(y):
        candidatos = [(y, 1, 1, 0)]
        alto = F(0)
        for _ in range(h+1):
            siguientes = []
            for x, p, q, e in candidatos:
                assert q*y == p*x + e
                if x % modulo == inicio:
                    alto = max(alto, F(p * ultima + e, q))
                siguientes.append((2*x, p, 2*q, 2*e))
                if x % 3 == 2:
                    siguientes.append(((2*x-1)//3, 3*p, 2*q, 2*e+p))
            candidatos = siguientes
        assert (y <= alto) == (y in cubiertos)
        return alto

    iguales = sum(y == techo(y) for y in cubiertos)
    elegidos = candidatos = topes_exactos = 0
    for z in salidas:
        assert z > techo(z)
        topes = []
        # Se conservan también las inversiones que no caben bajo el
        # techo. Decidir sólo después de ordenar todas las cotas.
        pila = [(z, 0, 1, 0, None)]
        while pila:
            x, r, q, e, cota = pila.pop()
            p = 3**r
            assert z*q == x*p + e
            if x % modulo == inicio:
                c = F(p * ultima + e, q)
                topes.append(min(cota, c) if cota is not None else c)
            if q == 1 << k:
                continue
            for previo in (2*x, (2*x-1)//3 if x % 3 == 2 else 0):
                if not previo:
                    continue
                impar = previo & 1
                if r + impar > w0:
                    continue
                nuevo_e = 2*e + impar*p
                limite = (3**(r+impar) * techo(previo) + nuevo_e) / (2*q)
                if cota is not None:
                    limite = min(cota, limite)
                pila.append((previo, r+impar, 2*q, nuevo_e, limite))
        topes.sort(reverse=True)
        for g in {1, 2, 3, isqrt(n), max(1, votos[z]), votos[z]+1}:
            assert (votos[z] >= g) == (len(topes) >= g and z <= topes[g-1])
        assert votos[z] == sum(z <= b for b in topes)
        elegidos += votos[z]
        candidatos += len(topes)
        topes_exactos += sum(z == b for b in topes)
    print(inicio, modulo, n, h, k, w0, len(salidas), elegidos,
          candidatos, iguales, topes_exactos)
    return iguales, topes_exactos, candidatos - elegidos


def ejecutar(n, k):
    print("x s N h k w0 salidas regulares candidatos fronteras_E fronteras_votos")
    suma = [0, 0, 0]
    for x, s in ((1, 3), (5, 9), (17, 27), (574085, 1594323)):
        for h in (0, 1, 3, 6, 9):
            datos = red(x, s, n, h, k)
            suma = [u + v for u, v in zip(suma, datos)]
    assert min(suma) > 0
    print("En el borde de E, del voto y excluidos", *suma)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--indices", type=int, required=True)
    parser.add_argument("--reloj", type=int, required=True)
    op = parser.parse_args()
    if not 1 <= op.indices <= 4096 or not 1 <= op.reloj <= 16:
        parser.error("Use de 1 a 4096 índices y reloj de 1 a 16")
    ejecutar(op.indices, op.reloj)
