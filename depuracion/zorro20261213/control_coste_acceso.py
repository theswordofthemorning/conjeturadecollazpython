"""Control de los dos relojes por preimágenes y de la distancia por anchura."""
from argparse import ArgumentParser
from collections import deque


def reserva(m):
    q = 1
    while q < 2**m:
        q *= 3
    assert 2**m <= q < 3*2**m
    return 3*q


def preimagenes(a):
    yield 2*a
    if a % 3 == 2:
        yield (2*a-1)//3


def avance(a):
    return a//2 if a % 2 == 0 else (3*a+1)//2


def meta(k, a):
    return (a == 81*k+20 or 12*(a+1) <= 9*k+2 or
            (a % 9 == 2 and a < 9*k+2) or (a % 81 == 20 and a < 81*k+20))


def cuadrado(k, m):
    z = 9*k+2
    visitas = 0
    for i in range(m+1):
        nivel = [z]
        for j in range(m+1):
            visitas += len(nivel)
            assert not any(meta(k, a) for a in nivel)
            if j < m:
                nivel = [a for b in nivel for a in preimagenes(b)]
        z = avance(z)
    return visitas


def distancia(k, limite):
    x = 9*k+2
    vistos = {x}
    cola = deque([(x, 0)])
    while cola:
        a, d = cola.popleft()
        if meta(k, a):
            return d, a
        if d < limite:
            for b in (avance(a), *preimagenes(a)):
                if b not in vistos:
                    vistos.add(b)
                    cola.append((b, d+1))
    return limite+1, None


def franja(h, reloj):
    m = (h-7)//2
    q = reserva(m)
    p = 2**(m+3)
    resto = q*((-3*pow(9*q, -1, p)) % p)
    k = 2**h+(resto-2**h) % (q*p)
    assert q*p < 2**h and 2**h <= k < 2**(h+1)
    assert k % q == 0 and (9*k+3) % p == 0
    d, a = distancia(k, max(m, reloj))
    assert d > m
    if h == 20 and reloj >= 20:
        assert k == 1156437 and (d, a) == (20, 81*760581+20)
        z = a
        for _ in range(d):
            z = avance(z)
        assert z == 9*k+2
        for _ in range(120):
            z = avance(z)
        assert z == 1
    print(h, m, q, k, cuadrado(k, m), d if a else '>'+str(d-1), a)


def bordes(racha, exceso):
    print('d divisor_de_k visitas_con_multiplicidad')
    for d in range(exceso+1):
        q, visitas = reserva(d), 0
        for i in range(racha+1):
            r = -3*pow(9*q, -1, 2**i) % 2**i
            for t in range(4):
                k = q*(r+2**i*t)
                x = 9*k+2
                assert (x+1) % 2**i == 0
                nivel = [3**i*((x+1)//2**i)-1]
                for j in range(i+d+1):
                    for a in nivel:
                        assert a >= 6*k+1
                        assert a % 9 != 2 or a >= x
                        assert a % 81 != 20 or a >= 9*x+2
                    visitas += len(nivel)
                    if j < i+d:
                        nivel = [a for b in nivel for a in preimagenes(b)]
        print(d, q, visitas)


def margenes():
    for n, x, b, e in [(100, 638, 944, 9251), (61, 642, 941, 9101)]:
        assert 3**(x*(n-2)) > 2**(1000*(n-1))
        assert 1000**1000 > 2**b*x**x*(1000-x)**(1000-x)
        assert 10*b*(n-2) > n*e
        print('1/'+str(n), x, b, e)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--alturas', type=int, required=True, nargs='+')
    p.add_argument('--racha', type=int, required=True)
    p.add_argument('--exceso', type=int, required=True)
    p.add_argument('--distancia', type=int, required=True)
    a = p.parse_args()
    if not __debug__ or min(a.alturas) < 7 or min(a.racha, a.exceso, a.distancia) < 0:
        p.error('Usar comprobaciones activas, alturas desde 7 y plazos no negativos.')
    margenes()
    bordes(a.racha, a.exceso)
    print('h m divisor_de_k k visitas distancia_hasta_meta valor')
    for h in a.alturas:
        franja(h, a.distancia)
