"""Encierra las constantes de renovación de los primeros cruces en intervalos racionales."""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb


def logaritmo(p):
    z = (p-1)/(p+1)
    assert 0 <= z <= Fraction(1, 5)
    parcial = sum(2*z**(2*k+1)/(2*k+1) for k in range(8))
    resto = 2*z**17 / (17*(1-z*z))
    return (parcial*10**12).__floor__(), ((parcial+resto)*10**12).__ceil__()


def por_resta(plazo):
    # Todo orden de j bits que termina por encima de la barrera ya cruzó.
    # Restar las continuaciones arbitrarias de cada primer cruce anterior.
    primeros = {}
    for j in range(1, plazo+1):
        s = 1
        while 3**s <= 2**j:
            s += 1
        if 3**(s-1) > 2**(j-1):
            continue
        anteriores = sum(n*comb(j-i, s-h) for (i,h), n in primeros.items()
                         if 0 <= s-h <= j-i)
        cantidad = comb(j,s) - anteriores
        if cantidad:
            primeros[j,s] = cantidad
    return primeros


def constantes(plazo):
    vivos = {0: 1}
    primeros = {}
    alcanzado = directa = inversa = media_inf = media_sup = Fraction()
    for j in range(1, plazo+1):
        nuevos = Counter()
        for s, n in vivos.items():
            for h in (s, s+1):
                if 3**h <= 2**j:
                    nuevos[h] += n
                    continue
                primeros[j,h] = primeros.get((j,h),0)+n
                p = Fraction(3**h, 2**j)
                prob = Fraction(n*3**h, 4**j)
                bajo, alto = logaritmo(p)
                media_inf += prob * bajo / 10**12
                media_sup += prob * alto / 10**12
                directa += prob * (1-1/p)
                inversa += prob * (1-1/p**2)
                alcanzado += prob
        vivos = nuevos
    assert primeros == por_resta(plazo)
    cola = 1-alcanzado
    assert cola == sum(Fraction(n*3**s,4**plazo) for s,n in vivos.items())
    media_sup += cola/2
    for p, numerador in enumerate((directa, inversa),1):
        bajo, alto = numerador/(p*media_sup), (numerador+cola)/(p*media_inf)
        print("p", p, "constante por millón en",
              (10**6*bajo).__floor__(), (10**6*alto).__ceil__())


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--plazo", required=True, type=int)
    args = opciones.parse_args()
    if args.plazo < 1:
        opciones.error("El plazo debe ser positivo.")
    constantes(args.plazo)
