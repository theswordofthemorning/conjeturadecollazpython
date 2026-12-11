"""Comprueba el presupuesto por grupos con aritmética racional en tramos finitos."""
import argparse
from fractions import Fraction
from math import prod

from cotejar_franjas import atajo


def minimos(valores):
    indices = [len(valores) - 1]
    for t in reversed(range(len(valores) - 1)):
        if valores[t] < valores[indices[-1]]:
            indices.append(t)
    return indices[::-1]


def cotejar(valores, esqueletos):
    assert len(set(valores)) == len(valores)
    assert len(set(esqueletos)) == len(esqueletos)
    correctores = [Fraction(x, p) for x, p in zip(valores, esqueletos)]
    assert correctores == sorted(correctores)
    fisicos = minimos(valores)
    puros = set(minimos(esqueletos))
    assert puros.issubset(fisicos)
    exceso = prod(Fraction(valores[j], valores[i])
                  for i, j in zip(fisicos, fisicos[1:]) if i not in puros)
    grupos = []
    origen = None
    for fecha in fisicos:
        if fecha not in puros and origen is None:
            origen = fecha
        if fecha in puros and origen is not None:
            assert esqueletos[fecha] == min(esqueletos[origen:])
            razon = Fraction(valores[fecha], valores[origen])
            gasto = Fraction(correctores[fecha], correctores[origen])
            assert razon * Fraction(esqueletos[origen], esqueletos[fecha]) == gasto
            grupos.append(razon)
            origen = None
    assert exceso == prod(grupos) <= correctores[-1] / correctores[0]
    return grupos


def comprobar_extremos(impares, pasos):
    divisiones = pasos - impares
    modulo = 2 ** (divisiones + 1)
    u = (1 + modulo // 2) * pow(3 ** impares, -1, modulo) % modulo + modulo
    inicio = 2 ** impares * u - 1
    valores = [inicio]
    for _ in range(pasos):
        valores.append(atajo(valores[-1]))
    assert [v % 2 for v in valores[:-1]] == [1] * impares + [0] * divisiones
    assert valores[-1] == (3 ** impares * u - 1) // 2 ** divisiones
    assert minimos(valores) == [0, pasos]
    print(f"h={pasos}, s={impares}, y/x={float(Fraction(valores[-1], inicio)):.9f}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--semillas", type=int, default=256)
    parser.add_argument("--pasos", type=int, default=20)
    args = parser.parse_args()
    assert args.semillas >= 1 and args.pasos >= 1
    assert cotejar([1, 4, 6, 8, 20], [1, 4, 3, 2, 5]) == [2]
    print("Control abstracto con un grupo de dos fechas y umbrales 5..8.")
    total = 0
    for inicio in range(1, args.semillas + 1):
        valores, esqueletos = [inicio], [Fraction(1)]
        for _ in range(args.pasos):
            x = valores[-1]
            y = atajo(x)
            if y in valores:
                break
            valores.append(y)
            esqueletos.append(esqueletos[-1] * Fraction(3 ** (x % 2), 2))
            cotejar(valores, esqueletos)
            total += 1
    print(f"{total} prefijos inyectivos verificados desde 1..{args.semillas}, hasta {args.pasos} pasos.")
    for impares, pasos in [(12, 19), (53, 84)]:
        comprobar_extremos(impares, pasos)


if __name__ == "__main__":
    main()
