"""Cálculo exacto del primer cruce y contraste de las cotas para plazos crecientes."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import comb


def masa(n, a, b):
    if a <= 3*b:
        return 3**n
    if not n:
        return 0
    return 3*masa(n-1, 2*a, b)+masa(n-1, 2*a-b, 3*b)


def fisico(n, w, escala):
    # Se recorre un período completo de k. Se guardan las preimágenes
    # físicas módulo la potencia de tres aún necesaria en cada paso.
    d = 1 if w % 3 == 0 else 0
    assert (2**d+w) % 3 == 2

    def cuenta(i, x, y):
        if y <= 3:
            return 1
        if not i:
            return 0
        total = cuenta(i-1, 2*x, 2*y)
        if x % 3 == 2:
            total += cuenta(i-1, (2*x-1)//3, (2*y-1)/3)
        return total

    hist = Counter()
    for k in range(1, 3**n+1):
        x = pow(2, 2*k-d, 3**(n+1))+w
        assert x % 3 == 2
        hist[cuenta(n, (2*x-1)//3, (2*Fraction(w, escala)-1)/3)] += 1
    return sum(i*c for i, c in hist.items()), 3**n-hist[0]


def inversas(pasos, contraste):
    print('Raíz, divisor, pasos, masa entera, índices con cruce')
    for w in (1, 3, 4, 7, 9, 10, 12, 18, 22, 27, 33, 36, 42, 60):
        for escala in (1, 2):
            a, b = 2*w-escala, 3*escala
            m = masa(pasos, a, b)
            assert m*(2*a+5*b)**2 <= 3**pasos*121*b*b
            otras, union = fisico(contraste, w, escala)
            assert otras == masa(contraste, a, b)
            assert union <= otras
            if w in (7, 12, 27, 33):
                print(w, escala, contraste, otras, union)
    print('Contraste directo, períodos de longitud', 3**contraste)
    print('Cota de masa ensayada hasta profundidad', pasos)


def extremos(pasos):
    # Lectura de las posiciones impares en orden inverso. Se comprueba
    # cada corte con origen entero o mitad de entero aún sin cruce.
    finales = Counter()
    for n in range(1, pasos+1):
        for palabra in range(1 << n):
            suma = Fraction(0)
            q = 0
            cortes = []
            for s in range(1, n+1):
                if palabra & (1 << (s-1)):
                    suma += Fraction(3**q, 2**s)
                    q += 1
                    cortes.append((s, q, suma))
                    finales[q, s] += 1
            for s, p, parcial in cortes:
                if 2*parcial >= suma:
                    continue
                assert suma < 2*Fraction(3, 2)**n*Fraction(3**p, 3**s)
                assert suma < 2*Fraction(3, 2)**q*Fraction(2**p, 2**s)
    for (q, s), n in finales.items():
        assert n == comb(s-1, q-1)*(2**(pasos-s+1)-1)
    print('Palabras y cortes comprobados', 2**(pasos+1)-2, sum(finales.values()))


def constantes():
    # Ritmo de los pasos y ritmo del peso con exponente 4/3.
    assert 3**17 < 2**27
    u = Fraction(125992, 100000)
    assert u**3 < 2
    assert Fraction(3, 2)**(137*4) < (3*(1-1/(2*u)))**(125*3)
    print('Ritmos válidos, pasos y peso', Fraction(17, 10), Fraction(137, 125))
    # Límite de la suma de (4w+13)^(-2) en dos restos módulo tres.
    assert Fraction(2178, 144*20000000) == Fraction(121, 160000000)


if __name__ == '__main__':
    opciones = ArgumentParser()
    opciones.add_argument('--pasos', type=int, required=True)
    opciones.add_argument('--contraste', type=int, required=True)
    args = opciones.parse_args()
    if not 1 <= args.contraste <= args.pasos:
        opciones.error('Se requiere 1 ≤ contraste ≤ pasos')
    inversas(args.pasos, args.contraste)
    extremos(args.pasos)
    constantes()
