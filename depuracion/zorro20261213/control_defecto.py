"""Constantes del límite inferior sobre los pasos anteriores al tramo final."""
from argparse import ArgumentParser
from fractions import Fraction
from math import prod

from control_potencias import directa


def verificar(hasta):
    # Valores extremos de la suma afín para ambas orientaciones.
    maximo = Fraction(0)
    for t in range(1, hasta+1):
        for r in range(1, t+1):
            a = 2**(t-r)*(3**r-2**r)
            for D, c in ((r+1, 2*3**r), (r-1, -2*3**(r-1))):
                w = Fraction(a+c-(3**D-2**D), 2**t)
                maximo = max(maximo, w)
    assert maximo == Fraction(19683, 1024)
    assert 19 <= maximo < 20
    print('Cota sobre w a pesos iguales', maximo)
    excesos = []
    for w in range(1, 20):
        h = next(i for i in range(64) if directa(w, i)[0] == 1)
        excesos.append(2*directa(w, h)[1]-h)
    assert max(excesos) == 0
    print('Excesos a la primera llegada para w de 1 a 19', *excesos)
    assert Fraction(3, 2)*Fraction(3, 4)**22 < Fraction(2, 3)
    derecha = 3*Fraction(3, 2)**hasta * prod(1+3**i for i in range(1, hasta+1))
    izquierda = 2*3**61
    assert izquierda > derecha
    print('A pesos desiguales, mínimo para k≥60 y máximo para d≤9', izquierda, derecha)
    # Segundo cálculo del producto y contraste de la desigualdad para
    # todos los k de la frontera, sin potencias de dos en el denominador.
    b = 1
    for i in range(1, hasta+1):
        b *= 3+3**(i+1)
        assert 2**(i+1)*3**61 > 3*b
    assert derecha*2**hasta == 3*b


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--hasta', type=int, choices=[10], required=True)
    verificar(opciones.parse_args().hasta)
