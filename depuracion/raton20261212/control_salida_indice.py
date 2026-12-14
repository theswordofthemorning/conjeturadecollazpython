"""Residuos simultáneos y tiempos exactos tras las imitaciones de Y."""

import argparse
from dirigir_siete import dirigir, iterar

GRUPOS = (20, 20, 9, 9, 63, 25, 36)
TESTIGOS = {
    3: (153, 256, 7685436522071232860824774728742664526398228131259841038507529666777344783927),
    5: (33, 64, 7826302302484666355),
}


def negativa(x, k):
    impares = 0
    for _ in range(k):
        if x & 1:
            impares += 1
            x = 3*x - 1
        x >>= 1
    return x, impares


def controlar_tabla():
    for c, (d, h, n) in TESTIGOS.items():
        x, i = iterar(n - 1, h)
        y, j = iterar(3**d*n - 1, h)
        assert n & 1 and n < 2**h and x == y and i == j + d
        for g in sorted(set(GRUPOS)):
            for k in range(460, 493):
                b, w = negativa(c*3**g - 1, k)
                resto, incremento = negativa(b, 33)
                assert b <= 136 and resto == b
                diferencia = k + 3 - c - w - g
                assert 11*diferencia <= 4*k and incremento >= 21
                if (c, g) in [(3, 63), (5, 20)]:
                    assert b == 1 and diferencia == d and incremento == 33
                else:
                    assert 3*diferencia >= k + 8 and incremento <= 22
                    if c == 3 and g == 20:
                        assert 11*diferencia + 31 >= 4*k and incremento == 21
    print("Ciclos y cotas verificados para 330 combinaciones y ambos testigos")


def construir(c, k):
    d, h, v = TESTIGOS[c]
    u = k + 3 - c
    p = v*pow(3, -(u - d), 1 << h) % (1 << h)
    for g in dict.fromkeys(GRUPOS):
        b, w = negativa(c*3**g - 1, k)
        a, i = iterar(3**u*p - 1, h)
        y, j = iterar(3**(w + g)*p - b, h)
        r, l, *_ = dirigir(a, y, 3**(u + i), 3**(w + g + j))
        assert h + l <= 23*h + 16*(4*k//11) + 52
        p += r << h
        h += l
    assert 0 < p < 1 << h and p & 1
    return (p << k) - c, k + h


def fase(t, bits, s):
    assert s + 2 >= bits
    divisor = 1 << (s + 3)
    q, resto = divmod(pow(9, t << s, divisor << bits) - 1, divisor)
    assert resto == 0
    return 3**453*q % (1 << bits)


def logaritmo(t, z, bits):
    base = fase(t, bits, bits)
    modulo = 1 << bits
    r = 0 if base % 8 == z % 8 else 1
    actual = base*3**r % modulo
    assert actual % 8 == z % 8
    potencia = 9
    for i in range(3, bits):
        if (actual ^ z) & (1 << i):
            r += 1 << (i - 2)
            actual = actual*potencia % modulo
        potencia = potencia*potencia % modulo
    assert actual == z and r < 1 << (bits - 2)
    if r < bits:
        r += 1 << (bits - 2)
    return r


def primer_tiempo(z, g, limite):
    # Segunda implementación, sin saltos de prefijo ni uso de los ciclos.
    x, y = 2 + z, 1 + 3**g*z
    balance = g
    for i in range(limite + 1):
        if x == y and balance == 0:
            return i
        balance += (y & 1) - (x & 1)
        x = x//2 if x % 2 == 0 else (3*x + 1)//2
        y = y//2 if y % 2 == 0 else (3*y + 1)//2
    raise AssertionError("El plazo calculado no alcanza")


def controlar(t, k, copias, mostrar):
    assert k >= 768 and t > 0 and t & 1
    c = 3 if t % 8 < 4 else 5
    z, bits = construir(c, k)
    r = logaritmo(t, z, bits)
    assert r >= bits and (z + c) % (2 << k) == 1 << k
    periodos = 1 << (bits - 2)
    base = fase(t, bits, bits - 2)
    for j in copias:
        assert base*pow(3, r + periodos*j, 1 << bits) % (1 << bits) == z
    tiempos = [primer_tiempo(z, g, bits) for g in GRUPOS]
    for g, h in zip(GRUPOS, tiempos):
        assert h > k and h <= bits
        if (c, g) in [(3, 63), (5, 20)]:
            d, tope, _ = TESTIGOS[c]
            assert k + d <= h <= k + tope
        else:
            assert h > k + k//3
        if (c, g) == (3, 20):
            assert h > k + (4*k - 32)//11
    print("t, k, c, bits, tiempos sobre m", t, k, c, bits, tiempos)
    if k == mostrar:
        print("z módulo 2^bits", z)
        print("r inicial, período 2^(bits-2)", r)


def principal():
    parser = argparse.ArgumentParser()
    parser.add_argument("--factores", nargs="+", type=int, required=True)
    parser.add_argument("--duraciones", nargs="+", type=int, required=True)
    parser.add_argument("--mostrar", type=int, required=True)
    parser.add_argument("--copias", nargs="+", type=int, required=True)
    args = parser.parse_args()
    controlar_tabla()
    for t in args.factores:
        for k in args.duraciones:
            controlar(t, k, args.copias, args.mostrar)


if __name__ == "__main__":
    principal()
