"""Coteja encuentros desde cualquier semilla menor con presupuesto de pasos impares."""

import argparse
from collections import Counter

from cotejar_brecha import paso


def minimo_anterior(maximo, presupuesto, plazo):
    # Para cada destino basta guardar el primer entero que llegó hasta él.
    # El orden ascendente garantiza que ese testigo sea el menor de todos.
    minimo = {}
    rampas = continuaciones = 0
    clases = Counter()
    for m in range(1, maximo + 1):
        y = m
        descenso = False
        encuentro = None
        rampa = True
        sin_tres, valoracion = m, 0
        while sin_tres % 3 == 0:
            sin_tres //= 3
            valoracion += 1
        piso = None
        for j in range(plazo + 1):
            if y in minimo and encuentro is None:
                encuentro = j
            descenso |= y < m
            if rampa and j + valoracion >= presupuesto:
                assert y not in minimo, (m, j, presupuesto, minimo[y])
                rampas += 1
            if j == presupuesto and rampa:
                piso = y
            if piso is not None and y >= piso:
                assert y not in minimo
                continuaciones += 1
            if j <= 6 and presupuesto == 1 and m % 3 == 0 and not descenso:
                if encuentro is not None:
                    assert j == 6 and m % 192 == 15 and encuentro == 6
                if j == 6:
                    assert (encuentro is not None) == (m % 192 == 15)
                    clases[m % 192] += 1
            rampa &= y % 2 == 1
            y = paso(y)
        y = m
        impares = 0
        visitados = set()
        while y not in visitados:
            minimo.setdefault(y, m)
            visitados.add(y)
            impares += y % 2
            if impares > presupuesto:
                break
            y = paso(y)
    if presupuesto == 1 and plazo >= 6 and maximo >= 192:
        assert sorted(clases) == [15, 27, 39, 63, 111, 123, 135, 159]
        print("múltiplos de tres sin descenso al paso seis, módulo 192:", *sorted(clases))
        print("descartados por el encuentro adicional:", 15)
    print("impares", presupuesto, "prefijos iniciales de impares comprobados", rampas,
          "puntos sobre el piso comprobados", continuaciones)


def familia(k):
    m, a = 64*k + 15, 54*k + 13
    assert a < m
    y = m
    for _ in range(6):
        y = paso(y)
        assert y > m
    assert y == paso(a) == 81*k + 20


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--maximo", required=True, type=int)
    opciones.add_argument("--impares", required=True, type=int)
    opciones.add_argument("--plazo", required=True, type=int)
    args = opciones.parse_args()
    if min(args.maximo, args.impares) < 1 or args.plazo < 0:
        opciones.error("El máximo y los impares deben ser positivos, y el plazo no negativo.")
    for k in range(args.maximo // 64 + 1):
        familia(k)
    for b in range(1, args.impares + 1):
        minimo_anterior(args.maximo, b, args.plazo)
