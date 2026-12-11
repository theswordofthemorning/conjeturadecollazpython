"""Mayorantes para visitantes de T(m), con valoración exacta de m y reloj libre."""

import argparse
from fractions import Fraction

from costo_primer_paso import primera_llegada


def verificar(maximo, hasta):
    por_impares = {}
    for z in range(1, maximo+1, 2):
        llegada = primera_llegada(z, 1000)
        if llegada is None:
            raise ValueError("El rango elegido requiere certificar una llegada más larga.")
        largo, s = llegada
        peso = Fraction(9**s, 4**largo)
        assert peso*z*z <= 1
        por_impares[s] = por_impares.get(s, 0) + peso
    actual = Fraction()
    for r in range(hasta+2):
        actual = Fraction(9,16)*actual + por_impares.get(r, 0)
        if r-1 in (1, 2, 5, 10, 20, 40, 80, 120, hasta):
            superior = (actual+Fraction(1,maximo))/6
            print("v",r-1,"cota de la fracción visitada por millón ≤",
                  (10**6*superior).__ceil__())
    qmax = max(por_impares)
    espera = 0
    while (2*Fraction(9,16)**espera + Fraction(1,maximo))/6 > Fraction(1,10**6):
        espera += 1
    print("máximo de impares a uno",qmax,"a lo sumo una millonésima para todo v ≥",
          qmax+espera-1)


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--maximo", required=True, type=int)
    opciones.add_argument("--hasta", required=True, type=int)
    args = opciones.parse_args()
    if args.maximo <= 10**6//6 or args.hasta < 1:
        opciones.error("Se requiere máximo>10^6/6 para certificar una millonésima, y hasta≥1.")
    verificar(args.maximo, args.hasta)
