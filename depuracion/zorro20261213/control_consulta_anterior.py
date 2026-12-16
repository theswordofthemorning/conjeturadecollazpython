"""Control de 4 cifras ternarias y comparación de consultas en la misma franja."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product

from saltos_simultaneos import leer


def cuatro():
    costes = [Fraction(1)]
    for r in range(1, 5):
        q = 3**r
        periodo = 2*q//3
        assert pow(2, periodo, q) == 1
        nuevos = []
        for y in range(q):
            suma = Fraction()
            for g in range(periodo):
                a = 2**(g+1)*y-1
                if a % 3 == 0:
                    suma += Fraction(9, 4**(g+1))*costes[(a//3) % (q//3)]
            nuevos.append(suma/(1-Fraction(1, 4**periodo)))
        costes = nuevos
    print('Costes a cuatro cifras multiplicados por 1000 y redondeados hacia arriba')
    for y, cota in [(43, Fraction(14, 100)), (173 % 81, Fraction(18, 100)),
                    (costes.index(max(costes)), Fraction(28))]:
        assert costes[y] < cota
        print(y, -(-1000*costes[y]//1))
    # Un cruce en las primeras cuatro entradas impares tendría a lo sumo dos pares.
    for y, e in [(43, 0), (173, 2)]:
        for w in range(1, 5):
            for esperas in product(range(3), repeat=w):
                if 3**w <= 2**(w+sum(esperas)+e):
                    continue
                z = y
                for g in esperas:
                    z, resto = divmod(2**(g+1)*z-1, 3)
                    if resto:
                        break
                else:
                    raise AssertionError((y, esperas))

    def cola(w):
        return Fraction(120*w+48, 90)

    once = 1 + Fraction(1, 4) + cola(8*11)/64
    veintinueve = 1 + cola(2*29)/4
    cuarenta_tres = 1 + veintinueve + cola(4*43)/16
    resto = once/4**4 + cuarenta_tres/4**6 + cola(256)/4**8
    assert resto < Fraction(27, 1000)
    riesgo = Fraction(14, 100)+Fraction(18, 100*16)+28*Fraction(27, 1000)
    assert riesgo < Fraction(91, 100)
    print('Resto y cota de la unión', resto, riesgo)


def cruce(h):
    a = (2**h-61+215)//216
    b = (2**(h+1)-61+215)//216
    directos = dobles = union = nuevos = 0
    primero = None
    for u in range(a, b):
        x = 1944*u+551
        p = 1152*u+326
        assert 9*(128*u+36)+2 == p < x and (x-2)//9 == 216*u+61
        assert leer(9*p+2, 4)[0][-1] == x
        assert leer(p, 7)[0][-1] == 81*u+23 and 12*(81*u+24) <= x
        origen = leer(x, h)[0]
        visitante = leer(9*x+2, h)[0]
        reunion = not set(origen).isdisjoint(visitante)
        bajo = 12*(min(visitante)+1) <= x
        ambos = bajo and 12*(min(origen)+1) <= x
        directos += reunion
        dobles += ambos
        union += reunion or ambos
        if bajo and not reunion and not ambos:
            nuevos += 1
            if primero is None:
                primero = x
    print(h, b-a, directos, dobles, union, nuevos, b-a-union-nuevos, primero)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--alturas', type=int, nargs='+', required=True)
    a = p.parse_args()
    if not __debug__ or min(a.alturas) < 1:
        p.error('Usar alturas positivas y comprobaciones activas.')
    cuatro()
    print('h familia reunión dos_bajos unión ganancia pendientes primer_x_nuevo')
    for h in a.alturas:
        cruce(h)
