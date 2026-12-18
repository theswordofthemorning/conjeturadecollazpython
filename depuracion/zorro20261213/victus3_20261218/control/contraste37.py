"""Segunda cuenta de las pendientes al paso 37, por bloques y por binomiales."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb


def bloques(y, trits, incremento, corte):
    potencia = 3**trits
    g = Fraction(incremento*potencia, 9*2**37)
    nodos = Counter()
    activos = []
    fuera = Counter()
    excepciones = set()

    def visita(x, r, e):
        if 3**r >= g*2**(r+e):
            assert 3**r == g*2**(r+e)
            excepciones.add((r+e, r, x))
        if r == trits:
            l = incremento.bit_length()-1 + r+e - 37
            activos.append((x, l))
            nodos[l] += 1
            return
        if x % 3 == 0:
            return
        d = 1 if x % 3 == 2 else 2
        u = (x*2**d-1)//3
        while e+d-1 <= corte:
            visita(u, r+1, e+d-1)
            d += 2
            u = 4*u+1
        fuera[r, e+d-1] += 1

    visita(y, 0, 0)
    assert excepciones == ({(36, 24, 36781471)} if y == 151167832 else set())
    # Se cobran todos los hermanos omitidos en progresión geométrica.
    extra = sum(n*Fraction(3**(r+1), 2**(r+1+e))**2 * Fraction(16, 15)
                * Fraction(12, 5)**(trits-1-r) / g**2 for (r, e), n in fuera.items())
    return activos, nodos, extra


@lru_cache(None)
def aditivos(d, trits):
    # Numerador de la inversión (2^l y - b)/3^w en la primera mejora.
    ramas = [(0, 0, 0)]
    palabras = []
    while ramas:
        l, w, b = ramas.pop()
        if (1 << (d+l)) < 3**(2+w):
            palabras.append((l, w, b))
        elif (1 << (d+l+trits-w)) < 3**(2+trits):
            ramas.extend([(l+1, w, 2*b), (l+1, w+1, 2*b+3**w)])
    return palabras


@lru_cache(None)
def binomiales(d, trits, reloj):
    anteriores = []
    abierto = Fraction(81, 4**d)
    pago = 0
    for w in range(1, reloj+1):
        l = (3**(w+2)).bit_length()-1-d
        if l > reloj:
            break
        if l < w:
            continue
        n = comb(l-1, w-1)
        for j, i, v in anteriores:
            n -= v*comb(l-j-1, w-i-1)
        assert n >= 0
        if n:
            anteriores.append((l, w, n))
            abierto -= Fraction(n*81*3**w, 4**(d+l))
            if w > trits:
                pago += Fraction(n, 3**w)
    assert abierto >= 0
    assert sum(n for l, w, n in anteriores if w <= trits) == len(aditivos(d, trits))
    return abierto+pago


def control(corte, trits, reloj):
    clases = bytearray(3**trits)
    resto = 0
    for y, e, s in [(151167832, 26, 2), (453503497, 27, 2), (100778554, 25, 4)]:
        activos, nodos, extra = bloques(y, e, s, corte)
        for x, d in activos:
            for l, w, b in aditivos(d, trits):
                modulo = 3**w
                u = (b-2**l*x)*pow(2**(37+l+d), -1, modulo) % modulo
                clases[u::modulo] = b"\x01"*(3**(trits-w))
        coste = sum(n*binomiales(d, trits, reloj) for d, n in nodos.items())
        resto += coste+extra
        print(y, len(activos), clases.count(1), -(-10**12*coste//1), -(-10**12*extra//1))
    print("Cotas por billón con resto por bloques")
    libre = Fraction(clases.count(0), len(clases))
    print(10**12*(libre-resto)//1, -(-10**12*libre//1))


if __name__ == "__main__":
    p = ArgumentParser()
    p.add_argument("--pares", required=True, type=int)
    p.add_argument("--trits", required=True, type=int)
    p.add_argument("--reloj", required=True, type=int)
    a = p.parse_args()
    assert a.pares >= 15 and 1 <= a.trits <= 15 and a.reloj >= 2*a.trits+8
    control(a.pares, a.trits, a.reloj)
