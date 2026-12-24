"""Prueba por pesos de los casos tempranos de R653 en el mapa binario.

El parámetro de peso limita los pasos impares a fecha d. No se fija d.
Se comparan un recorrido por llegadas y otro por desigualdades enteras.
"""

import argparse
from itertools import permutations


def exige(g, *datos):
    if not g:
        raise ValueError(datos)


def paridades(x, n):
    palabra = []
    for _ in range(n):
        palabra.append(x % 2)
        x = (3 * x + 1) // 2 if x % 2 else x // 2
    return x, tuple(palabra)


def directo(w):
    m = 3 ** w
    resultados = set()
    for y in range(1, m):
        if y % 3 == 0:
            continue
        visitas = []
        for p in range(4):
            x = y + p * m
            h = 0
            bits = 0
            for n in range(1, 4 * w + 2):
                h += x % 2
                if h > w:
                    break
                bits = 2 * bits + x % 2
                x = (3 * x + 1) // 2 if x % 2 else x // 2
                if x % m == y and (q := x // m) < 4 and p != q:
                    visitas.append((p, q, n, h, bits))
        for p, q, n, a, x in visitas:
            if not p or not q:
                continue
            for r, s, l, b, z in visitas:
                if len({p, q, r, s}) == 4 and (x ^ z) % (1 << min(n, l)) == 0:
                    resultados.add((y, p, q, n, a, r, s, l, b))
    return resultados


def intervalo(m, p, q, n, a):
    # Sea J=2**n, A=3**a. La visita requiere
    # 0 <= (J-A)y - (A*p-J*q)m <= 2**(n-a)*A.
    j, A = 1 << n, 3 ** a
    z = (A * p - j * q) * m
    u = z + (j >> a) * A
    k = j - A
    if k < 0:
        z, u, k = -u, -z, -k
    return max(1, -((-z) // k)), min(m - 1, u // k)


def filtra(w):
    m = 3 ** w
    candidatos = []
    for p, q in permutations(range(1, 4), 2):
        for n in range(1, 4 * w + 2):
            for a in range(min(n, w) + 1):
                lo, hi = intervalo(m, p, q, n, a)
                if lo <= hi:
                    candidatos.append((p, q, n, a, lo, hi))
    restantes = llegadas = 0
    resultados = set()
    for p, q, n, a, lo, hi in candidatos:
        t = 6 - p - q
        for r, s in ((t, 0), (0, t)):
            for l in range(1, 4 * w + 2):
                # Ambos recorridos son sufijos de la misma palabra.
                for b in range(max(0, a - max(n - l, 0)), min(w, l, a + max(l - n, 0)) + 1):
                    x, z = intervalo(m, r, s, l, b)
                    if max(x, lo) > min(z, hi):
                        continue
                    restantes += 1
                    for y in range(max(x, lo), min(z, hi) + 1):
                        if y % 3 == 0:
                            continue
                        llegadas += 1
                        u, j = paridades(y + m * p, n)
                        if u != y + m * q or sum(j) != a:
                            continue
                        v, k = paridades(y + m * r, l)
                        if v == y + m * s and sum(k) == b and j[-min(l, n):] == k[-min(l, n):]:
                            resultados.add((y, p, q, n, a, r, s, l, b))
    return len(candidatos), restantes, llegadas, resultados


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, default=26)
    p.add_argument("--literal", type=int, default=10)
    a = p.parse_args()
    exige(a.hasta >= 2 and 0 <= a.literal <= a.hasta, "parámetros")
    print("peso franjas parejas_intersectadas llegadas compatibles literal")
    for w in range(1, a.hasta + 1):
        n, r, y, datos = filtra(w)
        if w <= a.literal:
            exige(directo(w) == datos, w, "desacuerdo", datos)
        print(w, n, r, y, len(datos), int(w <= a.literal), flush=True)
        for fila in sorted(datos):
            print("visitas y p q n a r s m b", *fila, flush=True)


if __name__ == "__main__":
    main()
