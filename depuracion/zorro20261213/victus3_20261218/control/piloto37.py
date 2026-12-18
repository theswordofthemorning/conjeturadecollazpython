"""u>=0, t=62+2^21 u. Quién puede anticipar el testigo del paso 37."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache


def sitios():
    # sitio, trits fijados, exponente del factor de dos del incremento
    return [(151167832, 26, 1), (453503497, 27, 1), (100778554, 25, 2)]


def frontera(y, e, f, pares):
    # Tras k inversiones de las cuales w impares, el incremento es 2^(k+f)*3^(e-w).
    pila = [(y, 0, 0)]
    nodos = []
    fuera = Counter()
    iguales = []
    while pila:
        v, k, w = pila.pop()
        if 2**(k+f)*3**(e-w) <= 9*2**37:
            assert 2**(k+f)*3**(e-w) == 9*2**37
            assert v == 36781471
            iguales.append((k, w))
        if w == e:
            d = k+f-37
            assert d >= 4
            nodos.append((v, d))
        elif k-w > pares:
            # La mejor continuación con <=e impares sigue con pendiente demasiado alta.
            assert 2**(f+e+pares+1) > 9*2**37
            fuera[w] += 1
        elif v % 3:
            pila.append((2*v, k+1, w))
            if v % 3 == 2:
                pila.append(((2*v-1)//3, k+1, w+1))
    assert iguales == ([(36, 24)] if y == 151167832 else [])
    # Desde una frontera con e-w impares restantes, cada uno multiplica la suma de
    # ganancias cuadradas por <= (9/4)/(1-1/16) = 12/5.
    techo = sum(n * Fraction(9*2**37, 2**(f+w+pares+1)*3**(e-w))**2
                * Fraction(12, 5)**(e-w) for w, n in fuera.items())
    return nodos, techo


def cubre(v, d, limite, marcas):
    # Primer cruce. El nuevo sitio afín es x+c*r, r el parámetro libre.
    pila = [(v, 1 << (37+d), 0, 0, 0)]
    while pila:
        x, c, u, j, w = pila.pop()
        if 2**(d+j) < 3**(2+w):
            assert 1 <= w <= limite and x < 36781471+9*2**37*u
            marcas[u::3**w] = b"\x01"*3**(limite-w)
        elif 2**(d+j+limite-w) < 3**(limite+2):
            pila.append((2*x, 2*c, u, j+1, w))
            resto = (2-x)*pow(c, -1, 3) % 3
            pila.append(((2*(x+c*resto)-1)//3, 2*c, u+3**w*resto, j+1, w+1))


@lru_cache(None)
def cola(d, limite, reloj):
    # Los cruces con más impares que limite se cobran completos, sin
    # descontar solapes. Los primeros se cobran por unión de residuos.
    libres = {0: 1}
    cuenta = Counter()
    for j in range(1, reloj+1):
        nuevos = Counter()
        for w, n in libres.items():
            nuevos[w] += n
            if 2**(d+j) < 3**(w+3):
                cuenta[w+1] += n
            else:
                nuevos[w+1] += n
        libres = nuevos
    abierto = sum(Fraction(n*81*3**w, 4**(d+reloj)) for w, n in libres.items())
    return abierto + sum(Fraction(n, 3**w) for w, n in cuenta.items() if w>limite)


def por_billon(fraccion, subir):
    numerador = 10**12 * fraccion.numerator
    if subir:
        return -(-numerador // fraccion.denominator)
    return numerador // fraccion.denominator


def control(pares, limite, reloj):
    assert pares >= 15 and 1 <= limite <= 15 and reloj >= 2*limite+8
    marcas = bytearray(3**limite)
    resto = Fraction(0)
    print("Sitio, nodos, cruce directo acumulado, coste extra por 10^12, resto por 10^12")
    for y, e, f in sitios():
        nodos, frontera_alta = frontera(y, e, f, pares)
        for v, d in nodos:
            cubre(v, d, limite, marcas)
        cuentas = Counter(d for _, d in nodos)
        coste = sum(n*cola(d, limite, reloj) for d, n in cuentas.items())
        resto += coste + frontera_alta
        print(y, len(nodos), sum(marcas), por_billon(coste, True), por_billon(frontera_alta, True))
    efectivas = Fraction(sum(marcas), len(marcas))
    print("Cubiertas por las inversiones competidoras", sum(marcas), "de", len(marcas))
    print("Proporción por 10^12 con garantía de primera fecha y unicidad")
    print(por_billon(1-efectivas-resto, False), por_billon(1-efectivas, True))


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--pares", required=True, type=int)
    p.add_argument("--trits", required=True, type=int)
    p.add_argument("--reloj", required=True, type=int)
    args = p.parse_args()
    control(args.pares, args.trits, args.reloj)
