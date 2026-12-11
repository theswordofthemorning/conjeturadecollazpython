"""Verify the signed pair counts and the published lower bounds using integers."""
from fractions import Fraction
from math import comb


def etiqueta(x, h):
    peso = 0
    for _ in range(h):
        if x % 2:
            x = 3*x+1
            peso += 1
        x //= 2
    return x, peso


def contar(h, signo):
    total = 0
    for x in range(1, 2**h+1):
        y, s = etiqueta(x, h)
        z, r = etiqueta(9*x+signo, h)
        total += y == z and s == r+2
    return total


if __name__ == '__main__':
    cola = Fraction(3*sum(comb(2048, j) for j in range(1101, 2049)), 2**2048)
    for h, esperados in [(8, (19, 9)), (15, (3829, 3053))]:
        for signo, esperado in zip((1, -1), esperados):
            cuenta = contar(h, signo)
            assert cuenta == esperado
            minimo = Fraction(cuenta, 2**h) - cola
            print(h, signo, cuenta, '/', 2**h, 'lower bound in units of 0.001 percent:', int(minimo*100000))
    assert 2**299 <= Fraction(3, 2)**512 < 2**300
