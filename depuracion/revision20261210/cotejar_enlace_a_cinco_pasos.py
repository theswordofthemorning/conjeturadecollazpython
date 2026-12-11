"""Certifica por clases los enlaces a 3 mod 24 y su cota tras cinco pasos."""
import argparse
from fractions import Fraction

from cotejar_una_progresion_suficiente import clases, origen, paso


def enlaces(x, horizonte, exponentes):
    y = x
    impares = 0
    candidatos = []
    for j in range(horizonte + 1):
        e = exponentes[y % 27]
        m = origen(2, e, y)
        pendiente = Fraction((1 << (e + 2)) * 3 ** impares, 9 << j)
        candidatos.append((pendiente, m - pendiente * x, j))
        impares += y % 2
        y = paso(y)
    return candidatos


def por_clases(horizonte, exponentes):
    periodo = 27 << horizonte
    peor = (Fraction(0), Fraction(0))
    for x in range(1, periodo + 1):
        if x % 3 == 0:
            continue
        candidatos = enlaces(x, horizonte, exponentes)
        segundo = enlaces(x + periodo, horizonte, exponentes)
        assert candidatos == segundo
        g, b, _ = min(candidatos)
        peor = max(peor, (g, b))
        if horizonte == 5:
            assert g <= 4096 and g * x + b <= 4096 * x + 2275
    return peor


def por_restos(horizonte, exponentes):
    directas = {a: Fraction(4 << e, 9) for a, e in exponentes.items()}
    cotas = directas.copy()
    for _ in range(horizonte):
        nuevas = {}
        for a, directa in directas.items():
            par = cotas[(14 * a) % 27] / 2
            impar = 3 * cotas[(14 * (3 * a + 1)) % 27] / 2
            nuevas[a] = min(directa, max(par, impar))
        cotas = nuevas
    return max(cotas.values())


def base_finita(corte):
    total = 0
    mayor_reloj = 0
    for m in range(3, corte, 24):
        vistos = set()
        x = m
        while x != 1:
            assert x not in vistos
            vistos.add(x)
            x = paso(x)
        total += 1
        mayor_reloj = max(mayor_reloj, len(vistos))
    return total, mayor_reloj


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--horizonte', type=int, required=True)
    ap.add_argument('--corte', type=int, required=True)
    args = ap.parse_args()
    if args.horizonte < 0 or args.corte < 1:
        ap.error('Se requiere horizonte no negativo y corte positivo.')
    exponentes = clases(2, 1, 0)
    for h in range(args.horizonte + 1):
        g, b = por_clases(h, exponentes)
        assert g == por_restos(h, exponentes)
        print(f'h={h}, clases={18 << h}, peor pendiente={g}, '
              f'mayor aditivo a esa pendiente={b}.')
    base, reloj = base_finita(args.corte)
    print(f'Los {base} orígenes de 3 mod 24 inferiores a {args.corte} '
          f'llegan a 1. Mayor reloj observado={reloj}.')
