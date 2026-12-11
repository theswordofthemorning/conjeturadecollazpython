"""Decide todos los posibles bordes individuales del censo de encuentros."""

import argparse
from fractions import Fraction

from censar_encuentros_menores import mejores_palabras
from cotejar_brecha import paso


def limite(plazo, b):
    aditivo = Fraction(3, 2)**b - 1
    maximo = Fraction()
    for h in range(b + 1):
        for k in range(h, (3**h).bit_length() + 1):
            q = Fraction(3**h, 2**k)
            if q < 1:
                # A partir de este k la diferencia 1-q sólo crece.
                maximo = max(maximo, aditivo/(1-q))
                break
            inferior = 1
            for j in range(1, plazo + 1):
                umbral = q * 2**j
                while 3*inferior < umbral:
                    inferior *= 3
                assert inferior < umbral
                superior = 3*inferior
                if superior == umbral:
                    superior *= 3
                maximo = max(maximo, Fraction(j*inferior, 3*(umbral-inferior)),
                             aditivo*2**j/(superior-umbral))
    return maximo.__floor__() + 1


def guardar_destinos(m, b, anteriores):
    y, s = m, 0
    visitados = set()
    while y not in visitados:
        anteriores.add(y)
        visitados.add(y)
        s += y % 2
        if s > b:
            break
        y = paso(y)


def cotejar(plazo, b):
    techo = limite(plazo, b)
    mejores, _ = mejores_palabras(b)
    mod = 3**b
    anteriores = set()
    discrepancia_descenso = {}
    discrepancia_juntos = {}
    for m in range(1, techo+1):
        y, potencia, aditivo, dos = m, 1, 0, 1
        real = coef = conjuntos_reales = conjuntos_clases = True
        for j in range(plazo+1):
            h, k, aditivo_testigo = mejores[y % mod]
            izquierdo, derecho = potencia * 2**k, 3**h * dos
            real &= y >= m
            coef &= potencia >= dos
            conjuntos_reales &= real and y not in anteriores
            conjuntos_clases &= coef and (izquierdo > derecho or
                                          (izquierdo == derecho and aditivo >= aditivo_testigo))
            if m >= 2 and real != coef:
                discrepancia_descenso.setdefault(m, j)
            if m >= 2 and conjuntos_reales != conjuntos_clases:
                discrepancia_juntos.setdefault(m, j)
            if not real and not coef:
                break
            if y % 2:
                potencia *= 3
                aditivo = 3*aditivo + dos
            y = paso(y)
            dos *= 2
        guardar_destinos(m, b, anteriores)
    print("t", plazo, "b", b, "corte", techo, "diferencias de descenso", len(discrepancia_descenso),
          "diferencias conjuntas", len(discrepancia_juntos),
          "en múltiplos de tres", sum(m%3 == 0 for m in discrepancia_juntos))
    if discrepancia_descenso:
        print("primeros bordes de descenso por semilla", list(discrepancia_descenso.items())[:12])
    if discrepancia_juntos:
        print("primeros bordes conjuntos por semilla", list(discrepancia_juntos.items())[:12])
    return discrepancia_descenso, discrepancia_juntos


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--impares", required=True, type=int, nargs="+")
    opciones.add_argument("--plazo", required=True, type=int)
    args = opciones.parse_args()
    if args.plazo < 1 or min(args.impares) < 1:
        opciones.error("Se requieren presupuestos positivos.")
    for presupuesto in args.impares:
        cotejar(args.plazo, presupuesto)
