"""Masas de las desviaciones en una rampa, desde la referencia ternaria −1."""

import argparse
from fractions import Fraction


def destino(z, impares):
    x, largo = z, 0
    for h in range(1, impares+1):
        y = 3*x-1
        e = (y & -y).bit_length()-1
        x = y >> e
        largo += e
        if x == 1:
            return h, largo
    return None


def por_ramas(coste):
    # La rama que vuelve inmediatamente de 1 a 1 no es una desviación.
    salidas = {}
    pila = [(1, 0, 0)]
    while pila:
        x, h, largo = pila.pop()
        for e in range(1, coste-largo+1):
            z, residuo = divmod(2**e*x+1, 3)
            if residuo or z == 1:
                continue
            assert z not in salidas
            salidas[z] = h+1, largo+e
            pila.append((z, h+1, largo+e))
    return salidas


def verificar(maximo, impares, cotejo):
    masa = tardias = Fraction()
    ramas = por_ramas(cotejo)
    for z, camino in ramas.items():
        assert destino(z, cotejo) == camino
    for z in range(3, maximo+1, 2):
        camino = destino(z, impares)
        if camino:
            h, largo = camino
            if largo <= cotejo:
                assert ramas[z] == camino
            peso = Fraction(1,4**(largo-h))
            assert peso*z*z <= Fraction(9,16)**h
            masa += peso
            if h >= 2:
                # Un dígito adicional queda fijado por 3|m después de h gaps.
                resto = (pow(2,largo-h,3)-z) % 3
                factor = (Fraction(0), Fraction(3,5), Fraction(12,5))[resto]
                tardias += peso*factor
    # Suma de 1/z² por z>maximo ≤1/maximo. Para z≥3 basta la cota <1.
    error = Fraction(9,16*maximo) + Fraction(9,16)**(impares+1)
    superior = masa + error
    print("masa condicional mayorante de sitios posteriores al primero, por millón ≤",
          ((tardias+Fraction(12,5)*error)*10**6).__ceil__())
    print("masa de desviaciones por millón", (masa*10**6).__floor__(),
          (superior*10**6).__ceil__())
    print("fracción protegida de múltiplos de tres en la rampa, por millón ≥",
          ((1-3*superior)*10**6).__floor__())


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--maximo", required=True, type=int)
    opciones.add_argument("--impares", required=True, type=int)
    opciones.add_argument("--cotejo", required=True, type=int)
    args = opciones.parse_args()
    if min(args.maximo,args.impares,args.cotejo) < 1:
        opciones.error("Los tres límites deben ser positivos.")
    verificar(args.maximo, args.impares, args.cotejo)
