"""Cotas de Pandas transferidas a Colisiones, sin repetir los censos de cobertura."""

from fractions import Fraction as F
from math import factorial

from verificar_minimos_pandas import cota_logaritmica
from verificar_entradas import exp_superior


def comprobar():
    v = 3*2**31
    c = cota_logaritmica(31)
    u = F(42901,250000)
    assert c < u
    # Resto independiente: desde el término de grado 5 el cociente es <= u/6.
    mayorante = sum(u**j / factorial(j) for j in range(5)) + u**5/factorial(5)/(1-u/6)
    assert exp_superior(c) < mayorante < F(19,16)
    assert 2*(3+F(1,v))*u < F(103,100)
    print("cota logarítmica exacta", c)
    print("exp(c) < 19/16 y suma de reciprocos < 103/100")
    for inicio in range(2, 300):
        x = inicio
        impares = 0
        producto = F(1)
        for k in range(45):
            assert F(x*2**k,inicio*3**impares) == producto
            if x%2:
                producto *= 1 + F(1,3*x)
                impares += 1
                x = (3*x+1)//2
            else:
                x //= 2


if __name__ == "__main__":
    comprobar()
