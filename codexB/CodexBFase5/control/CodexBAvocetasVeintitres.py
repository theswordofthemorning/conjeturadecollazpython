"""Comprobación independiente de R1054 con el atajo de Collatz.

Se inspeccionan literalmente todos los pasos de los primeros niveles.
En niveles gigantes se comprueba exactamente la división por la potencia
de dos central, y se contrasta con la función afín de los primeros 20 pasos.
"""

import argparse
from itertools import combinations


def exige(hecho, *datos):
    if not hecho:
        raise ValueError(datos)


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def camino(x):
    tiempos = {}
    while x not in tiempos:
        tiempos[x] = len(tiempos)
        x = paso(x)
    exige(x in (1, 2), "ciclo", x)
    return tiempos


def avanza(x, n):
    w = 0
    for _ in range(n):
        w += x % 2
        x = paso(x)
    return w, x


def plazos():
    llegadas = [3845 + 6561 * p for p in range(4)]
    rutas = [camino(x) for x in llegadas]
    tabla = {}
    for p, q in combinations(range(4), 2):
        a, b = rutas[p], rutas[q]
        exige(llegadas[p] not in b and llegadas[q] not in a, "visita", p, q)
        t, u, v, x = min((max(a[y], b[y]), a[y], b[y], y) for y in a.keys() & b.keys())
        tabla[p, q] = t
        print("pareja", p, q, "tiempos", u, v, "valor", x)
    resultado = [max(tabla[0, j], tabla[p, q]) for j, p, q in ((1, 2, 3), (2, 1, 3), (3, 1, 2))]
    exige(resultado == [109, 109, 76], resultado)
    return llegadas


def nivel(k, literal, llegadas):
    n = 4374 * k
    d = 20 + n
    salto, resto = divmod(3845 << n, 6561)
    exige(resto == 3845, "resto", k)
    inicio = (salto << 20) + 614402
    exige(0 < inicio and inicio + 22 < (1 << d), "borde", k)
    for j in range(23):
        for p, y in enumerate(llegadas):
            x = inicio + j + (p << d)
            w, z = avanza(x, 20)
            exige(w == 8 and z == y << n, "paso 20", k, p, j)
            if literal:
                exige(avanza(z, n) == (0, y), "literal", k, p, j)
            else:
                exige(z >> n == y and z == ((z >> n) << n), "división", k, p, j)
    print(k, d, inicio.bit_length(), f"{inicio % 10**16:016d}",
          "literal" if literal else "división", d + 76)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--literal", type=int, default=2)
    p.add_argument("--saltos", nargs="*", type=int, default=[10, 100, 1000])
    a = p.parse_args()
    exige(a.literal >= 0 and all(k > a.literal for k in a.saltos), "parámetros")
    llegadas = plazos()
    print("vuelta altura bits_inicio ultimas_16_cifras modo plazo")
    for k in range(a.literal + 1):
        nivel(k, True, llegadas)
    for k in a.saltos:
        nivel(k, False, llegadas)


if __name__ == "__main__":
    main()
