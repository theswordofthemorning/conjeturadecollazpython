"""Profundidad común en dos ternas. Verificación por inversas y recorridos."""
from argparse import ArgumentParser
from collections import Counter

from control_meseta import iterar, limite, valoracion, visitas
from control_rama_impar import inversas


def recorrer(n, h):
    peso = 0
    for _ in range(h):
        if n & 1:
            n = 3*n+1
            peso += 1
        n //= 2
    return n, peso


def clasificar(n, h, maximo):
    y, w = recorrer(n, h)
    p = w+2
    modulo = 9 << h
    assert visitas(n, h, y, p) == (False, True)
    lados = []
    for x, q in [((y-2)//3, p-1), (3*y+2, p+1)]:
        m, j, b = min(v for v in inversas(x, q, h) if 0 < v[0] < n)
        z, u = recorrer(m, j)
        assert z == x and b == 2**j*3**(q-u) <= modulo
        lados.append((m, j, x, b))
    print('n, H, y, peso', n, h, y, w)
    print('Lados (visitante, reloj, destino, pendiente)', lados)
    k = limite(h-w)
    r = -(y+1)*pow(3**p, -1, 2**k) % 2**k
    N, J = n+modulo*r, h+k
    Y, U = recorrer(N, J)
    assert (recorrer(N, h)[0]+1) % 2**k == 0 and U == w+k
    M = 9 << J
    candidatos = list(inversas(Y, U+2, J))
    for b, j, d in candidatos:
        x, u = recorrer(b, j)
        assert (x, b//2**j, d) == (Y, x//3**u, 2**j*3**(U+2-u))
    potencial = any(b < N or d < M for b, j, d in candidatos)
    indice = 8*Y
    testigo = N+M*indice
    z, u = recorrer(testigo, J)
    assert u == U and z == Y+3**(U+2)*indice
    nuevos = sorted(inversas(z, U+2, J))
    assert nuevos == sorted((b+d*indice, j, d) for b, j, d in candidatos)
    assert any(0 < m < testigo for m, j, d in nuevos) == potencial
    print('K, r, N, J, Y', k, r, N, J, Y)
    print('Origen de prueba, candidatos, plazo común', testigo, len(nuevos), potencial)
    conteo = Counter()
    for t in range(maximo+1):
        a = valoracion(y+1+3**p*t)
        m = n+modulo*t
        assert recorrer(m, h) == (y+3**p*t, w)
        assert all(recorrer(b+d*t, j)[0] == x+3**q*t and b+d*t < m
                   for (b, j, x, d), q in zip(lados, (p-1, p+1)))
        for i in range(a+3):
            x, v = iterar(m, h+i)
            directas = [(b, j) for b, j, d in inversas(x, v+2, h+i) if 0 < b < m]
            if directas:
                b, j = directas[0]
                assert recorrer(b, j)[0] == x
                break
        else:
            raise AssertionError((m, a))
        if potencial:
            assert i == 1
        else:
            assert i == (1 if a == 0 else a+2)
        conteo[a, i] += 1
    print('Frecuencia de (racha, primer retraso)', sorted(conteo.items()))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--maximo', type=int, required=True)
    args = parser.parse_args()
    assert args.maximo >= 0
    for n, h in [(26367, 15), (10917631, 23)]:
        clasificar(n, h, args.maximo)
