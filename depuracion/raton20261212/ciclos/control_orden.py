"""Orden, ubicación y cantidad de giros. Aritmética exacta y controles circulares."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import gcd

from control_giros import M, ciclo, logaritmo, plazo


# L, S máximo, vecinos a,b,c,d y cota inferior numerador/10^exponente.
ESCALAS = (
    (57, 500, 137574877655837879, 86800083657021199, 9881527843552324, 6234549927241963, 38, 18),
    (56, 730, 68404182750971611, 43158234166327458, 9881527843552324, 6234549927241963, 74, 18),
    (53, 1280, 8348503535763010, 5267319278509397, 766512153894657, 483615324366283, 21, 17),
    (49, 6000, 517121682660006, 326267455807135, 83130157078217, 52449289519716, 42, 16),
    (46, 10240, 18340740190704, 11571718688839, 64789416887513, 40877570830877, 12, 15),
    (44, 24000, 8573543875303, 5409303924479, 9767196315401, 6162414764360, 65, 15),
    (42, 69000, 3798934114911, 2396860564955, 1193652440098, 753110839881, 54, 14),
    (37, 220000, 114208327604, 72057431991, 103768467013, 65470613321, 55, 13),
)

# S, divisor de la cota de proporción, L.
DENSIDAD = ((100, 10**12, 57), (1000, 3700000000, 53), (10000, 420000, 46),
            (65536, 640, 42), (200000, 2, 37))
# S, primer denominador excluido, L.
RETORNOS = ((82, 2, 57), (100, 2, 57), (160, 3, 57), (200, 4, 57), (236, 5, 57),
    (262, 5, 57), (500, 10, 57), (1000, 24, 53), (5000, 209, 49), (10000, 715, 46))
# Orden máximo, desacuerdos por unidad de orden, L.
ORDEN = ((4, 66, 57), (5, 65, 57), (6, 64, 57), (8, 62, 57), (10, 60, 56), (12, 59, 56),
    (16, 53, 53), (20, 52, 53), (24, 51, 53), (32, 43, 49), (64, 39, 49), (128, 35, 49),
    (160, 33, 49), (256, 26, 46), (512, 20, 46), (1024, 15, 44), (2048, 11, 44),
    (4096, 6, 42), (8192, 3, 42), (16384, 1, 44))


def ancho(s):
    return (65*(s//2)+40)//41


def radio(e, a, s):
    return plazo(15*(e+1)+((a+1)//2)*ancho(s), s//a)


def comprobar_numeros(terminos):
    l2, u2 = logaritmo(2, terminos)
    l3, u3 = logaritmo(3, terminos)
    cotas = {}
    for e, s, a, b, c, d, num, exp in ESCALAS:
        assert e <= 59 and a+c >= 1 << e and a*d-b*c == 1
        delta = Fraction(num, 10**exp)
        assert a*l2-b*u3 >= delta and c*u2-d*l3 < 0
        assert 3**(s//2) <= 2**ancho(s)
        assert 3*M*delta >= (130+ancho(s))*s+1
        cotas[e] = s
        print(f's≤{s} implica n≥2^{e} | Δ≥{num}/10^{exp} antes del corte')
    for s, divisor, e in DENSIDAD:
        assert s <= cotas[e]
        total = (15*(e+1)+2*ancho(s))*s
        assert divisor*total < 1 << e
        print(f's≤{s} | proporción propia < 1/{divisor} | base {total} en 2^{e}')
    for s, a, e in RETORNOS:
        assert s <= cotas[e] and 2 <= a <= s+1
        assert 2*s*radio(e, a, s) < 1 << e
        assert 2*a*radio(e, s+1, s) < 1 << e
        print(f's≤{s} | 1≤t≤{a-1} | error < 15 bits(n)+{((s+2)//2)*ancho(s)}')
    for limite, t, e in ORDEN:
        s = limite*t-1
        assert s <= cotas[e] and s//limite == t-1
        assert limite*radio(e, limite, s) < 1 << e
    print('Orden máximo, factor mínimo |', ' | '.join(f'{a},{t}' for a, t, _ in ORDEN))
    assert plazo(15*80+100, 100) < 1 << 79 and 15*79+51*ancho(100) == 5265
    for s in (82, 83, 100, 160, 500, 1000, 10000):
        b = 15*(s-15+1)+s
        assert plazo(b, s)+b+32 < 1 << (s-15)
        assert ancho(2*(b+16)) <= 2*b
        assert 2*(b+32) == 2*(b+16)+32
    print('Bordes | s≤100 da n<2^79 y distancia al extremo ≤5264 | inducción desde 82')


def comprobar_arcos(hasta):
    """Contrastar huecos entre inicios ordenados con los retornos de múltiplos."""
    casos = cierres = 0
    for n in range(2, hasta+1):
        for h in range(1, n):
            r = n//gcd(n, h)
            for a in range(1, r+2):
                inicios = sorted(i*h % n for i in range(a))
                hueco = min(j-i for i, j in zip(inicios, inicios[1:]+[inicios[0]+n], strict=True))
                retorno = min((min(t*h % n, -t*h % n) for t in range(1, a)), default=n)
                assert hueco == retorno
                if a == r:
                    cierres += 1
                    assert hueco == gcd(n, h) and hueco*r == n
                if a == r+1:
                    assert hueco == 0
                casos += 1
    print(f'n=2..{hasta} | {casos} familias de tramos | {cierres} cubiertas exactas')


def comprobar_fases(longitud):
    ciclos = giros = tramos = 0
    for n in range(2, longitud+1):
        for w in product((0, 1), repeat=n):
            if 3**sum(w) >= 1 << n or any(w[i:]+w[:i] <= w for i in range(1, n)):
                continue
            z, d = ciclo(w)
            ciclos += 1
            # Los límites se ensayan para numeradores sobre denominador impar d.
            b = (min(z)+d-1).bit_length()
            c = z.index(min(z))
            distancias = [sum(w[i] != w[(i+h)%n] for i in range(n)) for h in range(n)]
            for h in range(1, n):
                s = distancias[h]
                assert s > 0 and s%2 == 0
                giros += 1
                errores = [int(w[i] != w[(i+h)%n]) for i in range(n)]
                doble = errores*2
                prefijo = [0]
                for error in doble:
                    prefijo.append(prefijo[-1]+error)
                for largo in (0, 1, n//2, n, n+1):
                    suma = sum(prefijo[i+largo]-prefijo[i] for i in range(n))
                    assert suma == largo*s
                g = gcd(n, h)
                r = n//g
                for a in range(1, r+1):
                    inicio = c-(a//2)*h
                    filas = [(inicio+i*h)%n for i in range(a+1)]
                    bits = b+((a+1)//2)*ancho(s)
                    assert max(z[i] for i in filas)+d <= 1 << bits
                    hueco = min((min(t*h % n, -t*h % n) for t in range(1, a)), default=n)
                    costos = [prefijo[i+hueco]-prefijo[i] for i in filas[:-1]]
                    assert sum(costos) <= s and min(costos) <= s//a
                    assert hueco < plazo(bits, s//a)
                    if a == r:
                        assert hueco == g and sum(costos) == s
                    tramos += 1
                for limite in (0, s, n):
                    cerca = [i for i, valor in enumerate(distancias) if valor <= limite]
                    assert all(z[(c+i)%n]+d <= 1 << (b+ancho(limite)) for i in cerca)
                    assert len(cerca) <= (b+ancho(limite)+ancho(s))*s
    print(f'Períodos 2..{longitud} | {ciclos} ciclos racionales positivos primitivos | '
          f'{giros} giros | {tramos} selecciones centradas')


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--terminos', type=int, required=True)
    parser.add_argument('--longitud', type=int, required=True)
    parser.add_argument('--circulo', type=int, required=True)
    args = parser.parse_args()
    if not __debug__ or args.terminos < 1 or min(args.longitud, args.circulo) < 2:
        parser.error('Usar Python sin -O, términos positivos, longitud y círculo ≥ 2')
    comprobar_numeros(args.terminos)
    comprobar_arcos(args.circulo)
    comprobar_fases(args.longitud)


if __name__ == '__main__':
    main()
