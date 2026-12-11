"""Recuperación exacta de recuentos con residuo inferior a dos en tramos simples."""

from argparse import ArgumentParser
from array import array
from bisect import bisect_left
from fractions import Fraction
from itertools import accumulate
from math import factorial, lcm


B = 3 << 17
K = 17
M = 384
Q = 256
LAMBDA = 5
ULTIMOS = 3
COLA = 1024


def pesos_sufijos():
    cantidad = 2**ULTIMOS
    casos = []
    for residuo_excluido in range(3):
        pesos = []
        for h in range(cantidad):
            # x >= (8b+h) 2^(m-3); x divisible por 3 en una clase de 8b+h.
            pesos.append(sum((Fraction(cantidad, cantidad*b+h) for b in (3, 4, 5)
                              if (cantidad*b+h) % 3 != residuo_excluido), Fraction()))
        casos.append([Fraction()] + list(accumulate(sorted(pesos, reverse=True))))
    maximos = [max(c[j] for c in casos) for j in range(cantidad+1)]
    # Cotejo independiente de cada máximo recorriendo los 256 subconjuntos.
    directos = [Fraction()] * (cantidad+1)
    for mascara in range(1 << cantidad):
        j = mascara.bit_count()
        for c in range(3):
            peso = sum((Fraction(cantidad, a) for a in range(3*cantidad, 6*cantidad)
                        if a % 3 != c and mascara & (1 << (a % cantidad))), Fraction())
            directos[j] = max(directos[j], peso)
    assert maximos == directos
    return maximos


def certificado_alto():
    valores = [i << e for e in range(23) for i in range(Q, 2*Q) if i << e >= LAMBDA*Q]
    desborde = len(valores)

    def indice(a, b):
        return -1 if a <= LAMBDA*Q*b else bisect_left(valores, (a+b-1)//b)

    ramas = [(indice(v, 2), indice((3*B+1)*(v+Q), 2*B)) for v in valores]
    ramas.append((desborde, desborde))
    assert valores[0] == LAMBDA*Q
    assert Fraction((3*B+1)*(valores[-1]+Q), 2*B*Q) < 2**32
    # El mismo coste logarítmico de la prueba de Pandas vale para v>=5.
    assert (Fraction(3*B+1, B) * Fraction(LAMBDA+1, 4*LAMBDA))**16 < Fraction(1, 2)

    supervivientes = [1] * len(ramas)
    for _ in range(ULTIMOS):
        supervivientes = [sum(supervivientes[h] for h in par if h >= 0) for par in ramas]
    pesos = pesos_sufijos()
    denominador = lcm(*(p.denominator for p in pesos), 12)
    por_estado = [int(pesos[s]*denominador) for s in supervivientes]
    palabras = [0] * len(ramas)
    palabras[0] = 1
    suma = 0
    for d in range(M):
        m = d + ULTIMOS
        if K <= m < M:
            suma += sum(c*p for c, p in zip(palabras, por_estado)) << (M-m)
        siguientes = [0] * len(palabras)
        for c, par in zip(palabras, ramas):
            for h in par:
                if h >= 0:
                    siguientes[h] += c
        palabras = siguientes
    # Desde M se vuelve al peso 7/12 por palabra de longitud completa.
    suma += (7*denominador//12)*COLA*sum(palabras)
    # Cotejo inverso: cada prefijo de longitud d cobra el peso de sus ocho
    # extensiones a d+3 y hereda el coste de los dos hijos. Unidad común 2^(-M).
    coste = [7*denominador//12*COLA] * len(ramas)
    for d in reversed(range(M)):
        m = d + ULTIMOS
        factor = (1 << (M-m)) if K <= m < M else 0
        coste = [factor*p + sum(coste[h] for h in par if h >= 0)
                 for p, par in zip(por_estado, ramas)]
    assert coste[0] == suma
    masa_ponderada = Fraction(suma, denominador << M)
    f = 1 + Fraction(LAMBDA*(B+1), 3*B+1)
    cota = Fraction(2*LAMBDA, B) + f*(Fraction(2*K+3, B) + masa_ponderada)
    assert cota < Fraction(7, 5)
    return cota


def certificado_bajo():
    # Inducción fuerte: al llegar a y<n se reutilizan E(y), O(y). Los enteros
    # intermedios pueden superar B. Un tiempo agotado invalida el certificado.
    divisiones, impares = (array('L', [0])*B for _ in range(2))
    testigos = []
    maximo = Fraction(2**61, 3**32*993)
    for n in range(1, B):
        y, e, o = n, 0, 0
        while n != 1 and y >= n and e < 2000:
            if y % 2:
                y = 3*y+1
                o += 1
            y //= 2
            e += 1
        assert n == 1 or 0 < y < n, n
        divisiones[n], impares[n] = e+divisiones[y], o+impares[y]
        num = (1 << divisiones[n])*maximo.denominator
        den = n*3**impares[n]*maximo.numerator
        assert num <= den, n
        if num == den:
            testigos.append(n)
    assert testigos == [993*2**i for i in range(9)]
    # Otra cronología: eliminar de golpe todas las potencias de dos, desde
    # cada semilla hasta un impar previamente certificado o directamente hasta 1.
    por_impar = {1: (0, 0)}
    for n in range(1, B):
        g = (n & -n).bit_length()-1
        y, e, o = n >> g, g, 0
        while y not in por_impar and o < 2000:
            salto = 3*y+1
            g = (salto & -salto).bit_length()-1
            y = salto >> g
            e += g
            o += 1
        assert y in por_impar
        e += por_impar[y][0]
        o += por_impar[y][1]
        assert (e, o) == (divisiones[n], impares[n])
        if n % 2:
            por_impar[n] = (e, o)
    return maximo, testigos


def verificar():
    cota = certificado_alto()
    maximo, testigos = certificado_bajo()
    t = Fraction(7, 15)
    # Desde el término de orden 7, el cociente sucesivo es a lo sumo t/8.
    exp_superior = sum(t**j/factorial(j) for j in range(7)) + t**7/factorial(7)/(1-t/8)
    assert exp_superior*maximo < 2
    print(f"Corte {B}, último nivel {M}, R alto < 7/5; cota exacta {cota}.")
    print(f"Base de {B-1} semillas, máximo {maximo}; testigos {testigos}.")
    print(f"Cota de residuo global {exp_superior*maximo} < 2.")


if __name__ == "__main__":
    ArgumentParser(description=__doc__).parse_args()
    verificar()
