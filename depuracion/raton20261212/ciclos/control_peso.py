"""Ventanas móviles del atajo. Cotejo por fracciones y palabras primitivas."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import ceil, prod

from control_giros import LARGO, M, ciclo, logaritmo, plazo


ESPERADOS = {
    86: [],
    88: [*range(13, 30), 32],
    90: [*range(10, 38), 39, 40],
    92: [*range(8, 49)],
    94: [*range(7, 55), 56],
    96: [*range(7, 63), 65],
    98: [*range(6, 68), 69, 70],
    100: [*range(6, 76), 78],
}


def factor(p, h):
    return max(Fraction(1), Fraction(317*p, 200*h))


def precio(s, h):
    """Cota en milésimas. La pareja se computa sin expandir los productos."""
    g = min(h, 128)
    q = 81 if h >= 128 else 631*g//1000
    techo = factor(g, g)*factor(g if h >= 128 else g-1, g)
    cola = 1000
    for j in range(s-1, 0, -2):
        p = min(g, q+min(j-1, s-j+1))
        r = min(g, q+min(j, s-j))
        primera = factor(p, g)
        segunda = factor(r, g)
        cola = ceil(1000*(1+primera)+min(primera*segunda, techo)*cola)
    return cola


def directo(s, h):
    """Explora pesos consecutivos de diferencia uno, sin emparejar ni redondear."""
    q = 631*h//1000
    factores = [factor(p, h) for p in range(h+1)]
    cola = [Fraction(1)]*(q+1)
    for i in range(1, s+1):
        anterior = cola
        cola = []
        for p in range(min(h, q+i, q+s-i)+1):
            vecinos = [anterior[j] for j in (p-1, p+1) if 0 <= j < len(anterior)]
            if not vecinos:
                cola.append(Fraction(1))
                continue
            cola.append(1+factores[p]*max(vecinos))
    return max(cola)


def comprobar_aritmetica(terminos):
    l2, u2 = logaritmo(2, terminos)
    l3, u3 = logaritmo(3, terminos)
    assert 1000*u2 < 631*l3 and u3+Fraction(5264, 3*M) < Fraction(317, 200)*l2
    assert 3**50 < 2**80
    assert 210*100+Fraction(2**65, 2**50) < Fraction(3*2**80*25, 10**21)
    assert plazo(210, 60)+max(plazo(210, 50), 2*plazo(210, 39)) < 2**57
    assert 41*70*19+Fraction(LARGO*9, 2**59) < Fraction(27*M*17, 10**19)
    assert 128*631 <= 1000*81
    print('Cotas de logaritmos, piso, 41 marcas y grupo 128..5264 comprobados')
    for s, esperados in ESPERADOS.items():
        tabla = [precio(s, h) for h in range(1, 129)]
        quedan = []
        extremos = []
        for h in range(1, 5265):
            coste = tabla[min(h, 128)-1]
            if (1185+2*h+1)*coste >= 1000*2**65 or (80+2*h+1)*coste >= 1000*LARGO:
                quedan.append(h)
            extremos.append(((80+2*h+1)*coste, h))
        assert quedan == esperados
        if s == 86:
            print('Mayor numerador con b=80 y s≤86, índice |', max(extremos))
        print(f's≤{s} | {len(quedan)} desplazamientos hasta inversión | {quedan}')
    for s in (86, 88, 100):
        for h in range(1, 79):
            assert 1000*directo(s, h) <= precio(s, h)
    print('234 comparaciones con la recurrencia racional de un tramo sin redondeo')


def comprobar_ventanas(longitud):
    ciclos = giros = ventanas = tramos = saltos = 0
    for n in range(2, longitud+1):
        for w in product((0, 1), repeat=n):
            if 3**sum(w) >= 1 << n or any(w[i:]+w[:i] <= w for i in range(1, n)):
                continue
            z, d = ciclo(w)
            saltos += sum(z[(i+1)%n] > 2*z[i] for i in range(n))
            ciclos += 1
            m = z.index(min(z))
            for h in range(1, n):
                giros += 1
                origen = m-h
                valores = [z[(origen+i)%n] for i in range(2*n+1)]
                bits = [a%2 for a in valores]
                # Para z/d<1 el paso impar puede superar 2z. El margen d
                # mantiene el cambio de altura en un bit por paso.
                alturas = [a+d for a in valores]
                pesos = [sum(bits[i:i+h]) for i in range(n+1)]
                assert pesos[0] == pesos[n] <= 631*h//1000
                diferencias = [i for i in range(n) if bits[i] != bits[i+h]]
                s = len(diferencias)
                assert 0 < s and s%2 == 0
                inicio = cambios = 0
                for i in range(n):
                    ventanas += 1
                    assert pesos[i+1]-pesos[i] == bits[i+h]-bits[i]
                    assert pesos[i] <= pesos[0]+min(cambios, s-cambios)
                    producto = prod(alturas[i:i+h])
                    assert prod(alturas[i+1:i+h+1])*alturas[i] == producto*alturas[i+h]
                    assert max(alturas[i], alturas[i+h])**h <= producto << (h*h)
                    if bits[i] != bits[i+h] or i == n-1:
                        tramos += 1
                        assert pesos[inicio] == pesos[i]
                        assert 1 << ((i+1-inicio)*h) <= prod(alturas[inicio:inicio+h]) << (h*(h+1))
                        cambios += bits[i] != bits[i+h]
                        inicio = i+1
                assert cambios == s
    print(f'Pasos con numerador siguiente mayor que el doble | {saltos} | altura racional con z+d')
    print(f'Períodos 2..{longitud} | {ciclos} ciclos racionales positivos primitivos | '
          f'{giros} giros | {ventanas} ventanas | {tramos} tramos')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--terminos', type=int, required=True)
    parser.add_argument('--longitud', type=int, required=True)
    args = parser.parse_args()
    if not __debug__ or args.terminos < 1 or args.longitud < 2:
        parser.error('Usar Python sin -O, términos positivos y longitud ≥ 2')
    comprobar_aritmetica(args.terminos)
    comprobar_ventanas(args.longitud)


if __name__ == '__main__':
    main()
