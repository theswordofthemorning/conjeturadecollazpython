"""Cotejo con enteros del transporte de fracciones entre dos palabras de T."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product
from math import comb

from control_cuenta_camaleonas import palabra, realizar
from control_rangos_camaleonas import construir, errores, historia

FILAS = [(654, 412), (569, 378), (449, 330)]
PARES = [((0, 0, 0, 1, 1, 0), (0, 0, 1, 1, 0, 0)),
         ((1, 1, 1, 0), (1, 1, 0, 1))]


def afin(w):
    """Suma por posiciones de los unos, en orden inverso al recorrido."""
    r = 0
    potencia = 1
    for i in range(len(w)-1, -1, -1):
        if w[i]:
            r += potencia << i
            potencia *= 3
    return potencia, r


def fijos(hasta):
    total = no_enteros = pares_once = 0
    vistos = set()
    for l in range(1, hasta+1):
        grupos = [[] for _ in range(l+1)]
        for w in product((0, 1), repeat=l):
            x = realizar(w)
            p, r = afin(w)
            fin = historia(x, l)[0][-1]
            assert p*x + r == fin << l
            grupos[sum(w)].append((w, x, fin, r))
        cantidad = 0
        for peso, grupo in enumerate(grupos):
            tres = 3**peso
            for (u, x, X, ru), (v, y, Y, rv) in product(grupo, repeat=2):
                cantidad += 1
                fraccion = Fraction(ru-rv, (1 << l)-tres)
                a, b = fraccion.numerator, fraccion.denominator
                assert ((b*(X-Y)-a) << l) == tres*(b*(x-y)-a)
                if b > 1:
                    no_enteros += 1
                    assert (b*(x-y)-a) % (1 << l) == 0
                    assert abs(b*(x-y)-a) >= 1 << l
                if (a, b) == (4, 11):
                    pares_once += 1
                    vistos.add((u, v))
        assert cantidad == comb(2*l, l)
        total += cantidad
    if hasta >= 6:
        assert set(PARES) <= vistos
    print(f'Longitudes 1 a {hasta} | pares ordenados del mismo peso {total} | fracción no entera {no_enteros} | 4/11 en {pares_once}')
    for w, z in PARES:
        print(''.join(map(str, w)), ''.join(map(str, z)), '| peso', sum(w),
              '| restos', afin(w)[1], afin(z)[1])
    assert palabra(1, 2*hasta) == (1, 0)*hasta
    assert palabra(2, 2*hasta) == (0, 1)*hasta
    print('Excepción entera | 1 y 2 | 10 y 01 | diferencia fija −1')


def realizar_nivel(u, q, k, w):
    j = u*k
    h = j//2
    assert len(w) == j and sum(w) == q*k
    x = realizar(w)
    if x % 3 == 0:
        x += 1 << j
    xs, s, _ = historia(x, j)
    assert x > 0 and x % 3 and s[-1] == q*k and s[h] == q*k//2
    assert tuple(n & 1 for n in xs[:-1]) == w
    assert x**12 >= 1 << (5*h)
    assert x*(u**u)**k >= (2**u*q**q*(u-q)**(u-q))**k
    return xs, s


def dos_lados(orden, h, p, sobra):
    lados = []
    for lado in (0, 1):
        w = tuple(bit for i in orden for bit in PARES[i][lado])
        r = p-sum(w)
        assert 0 <= r <= h-len(w) <= 9
        lados.append(w + (1,)*r + (0,)*(h-len(w)-r))
    return lados[0] + lados[1] + (0,)*sobra


def ordenes(a, b):
    yield (0,)*a + (1,)*b
    yield (1,)*b + (0,)*a
    yield (1, 0)*min(a, b) + (1,)*max(0, b-a) + (0,)*max(0, a-b)


def mezcla(u, q, k):
    j = u*k
    h, p = j//2, q*k//2
    a, b = (3*h-4*p)//10, (3*p-h)//5
    l = 6*a+4*b
    assert a > 0 and b > 0 and 5*(2*(h-l)+4) <= 2*h
    total = comb(a+b, a)
    for orden in ordenes(a, b):
        w = dos_lados(orden, h, p, j%2)
        xs, s = realizar_nivel(u, q, k, w)
        marcas = historia(xs[0], h)[2]
        opuestas = historia(xs[h], h)[2]
        dif = errores(marcas, opuestas)
        assert len(dif)*2 == l and 10*len(dif) > h
        cortes = [-1] + dif + [h]
        assert 5*max(y-x-1 for x, y in zip(cortes, cortes[1:])) < 4*h
        t = 0
        inicial = 11*(xs[0]-xs[h])-4
        assert inicial and inicial % (1 << l) == 0
        for i in orden:
            t += len(PARES[i][0])
            assert s[t] == s[h+t]-s[h]
            assert ((11*(xs[t]-xs[h+t])-4) << t) == inicial*3**s[t]
        assert t == l
    return a, b, l//2, total.bit_length()-1


def veinte(u, q, k):
    j = u*k
    h, p = j//2, q*k//2
    bloques = h//20
    # Misma construcción que en el control anterior, sin presuponer la forma de la cola.
    w = construir(h, p, bloques, 20) + (0,)*(j%2)
    xs, s = realizar_nivel(u, q, k, w)
    z = h-p-bloques
    n = (z+17)//18
    t = 20*n
    l = 20*(bloques-n)
    f = 19*n-z
    assert w[t:t+l] == ((1, 0)+(1,)*18)*(bloques-n)
    assert w[h+t:h+t+l] == ((0, 1)+(1,)*18)*(bloques-n)
    assert s[t] == f == s[h+t]-s[h]
    a, b = 3**18, 3**19-2**20
    assert 0 < a < b <= 2**31
    delta = b*(xs[t]-xs[h+t])-a
    assert delta and delta % (1 << l) == 0
    assert 5*33+3*t < 5*l and 5*(h-t-l+32+2*f) <= 2*h
    return t, l, f


def main():
    parser = ArgumentParser()
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--escalas', type=int, nargs='+', required=True)
    args = parser.parse_args()
    if not __debug__ or min(args.hasta, *args.escalas) < 1:
        parser.error('Ejecutar con parámetros positivos y sin -O')
    fijos(args.hasta)
    print('Tres órdenes de A y B y la construcción dispersa cada veinte en cada fila')
    print('u q k | h | A B diferencias piso(log₂ órdenes) | t ℓ f cada veinte')
    for u, q in FILAS:
        for k in args.escalas:
            print(u, q, k, '|', u*k//2, '|', *mezcla(u, q, k), '|', *veinte(u, q, k))


if __name__ == '__main__':
    main()
