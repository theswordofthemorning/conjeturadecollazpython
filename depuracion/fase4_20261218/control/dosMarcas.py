"""Dos marcas, identidades afines, controles de palabras y padres en enteros."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from pathlib import Path


def paso(n):
    return (3*n+1)//2 if n % 2 else n//2


def recorrido(x, largo):
    w = 0
    for _ in range(largo):
        w += x % 2
        x = paso(x)
    return w, x


def palabra(codigo, n):
    unos = f = b = 0
    for i in range(n):
        if codigo >> i & 1:
            unos += 1
            f *= 3
            b = 3*b+2**i
        else:
            f += 2**i
    return unos, f, b


def enumerar(limite):
    anteriores = []
    previos = []
    for n in range(limite+1):
        clases = Counter()
        actual = []
        for codigo in range(2**n):
            w, f, b = palabra(codigo, n)
            actual.append((w, f))
            p = 3**w
            assert 0 <= f <= (2**(n-w)-1)*p and f == b+2**n-p
            x = -b*pow(p, -1, 2**n) % (2**n)
            assert recorrido(x, n) == (w, (p*x+b)//2**n)
            clases[w, f % p] += 1
            if n:
                u, g = previos[codigo//2]
                assert f == 2*g+(0 if codigo % 2 else 3**u)
                if f >= p:
                    i, ceros = 1, 1-codigo % 2
                    while anteriores[n-i][codigo >> i][1] >= 3**anteriores[n-i][codigo >> i][0]:
                        ceros += 1-(codigo >> i & 1)
                        i += 1
                    assert i <= 4*ceros
        assert all(total <= 2**(n-w) for (w, _), total in clases.items())
        previos = actual
        anteriores.append(previos)
        print("palabras", n, 2**n, len(clases), max(clases.values()), sep=",")


def centrar(v, d):
    w, y = recorrido(v, d)
    if not y % 2:
        v += 2**d
        y += 3**w
    return v, w, y


def exponente(r):
    h = int(r % 3 == 0)
    a = paso(r) if h else r
    for j in range(18):
        if (2**j*a+1) % 3**(2+h) == 0:
            return h, j
    raise ValueError(r)


@lru_cache(None)
def prepara(j, ceros, d, completo):
    t = j+ceros
    A, b = 12*(t+2), 3*t
    M = A+b
    n = M+2+j
    k = max(n+ceros+1, 32*(d+1) if completo else 0)
    F = 3**M + 2**(A+1)*3**b + (2**j-1)*2**(M+2)
    patron = ((2**A-1) << 1) + ((2**b-1) << (A+2))
    assert palabra(patron, n)[:2] == (M, F)
    assert F < 3**k and 9*2**(j+2+k) < 4*3**k
    inv = pow(3**k, -1, 2**(n+d+1))
    return A, b, M, n, k, F, inv


def racha(z, n):
    assert (z+1) % 2**n == 0
    return (z+1)//2**n*3**n-1


def probar(r, t0, D, completo):
    h, j = exponente(r)
    d = D-h
    origen = r+589824*t0
    a0 = paso(origen) if h else origen
    assert a0 % 2 and a0 % 3
    a0, w, y0 = centrar(a0, d)
    ceros = d-w
    A, b, M, n, k, F, inv = prepara(j, ceros, d, completo)
    m = k-M-1
    escala = 2**(n+d+1)
    s0 = ((a0+1)*2**n-F)*inv % escala
    assert s0 > 0 and m > 0
    B = 2**d*y0-3**w*a0
    for s in (s0, s0+escala):
        z = 3*2**m*s-1
        a = (3**k*s+F)//2**n-1
        x = (2*a-1)//3 if h else a
        assert x % 589824 == r and (x-origen) % 2**D == 0
        assert 0 < z < x and z % 6 == 5 and a == (paso(x) if h else x)
        assert (a-a0) % 2**(d+1) == 0
        v = racha(z, m)
        assert v % 2 == 0
        v = racha(v//2, A)
        assert v % 2 == 0
        v = racha(v//2, b)
        assert v == 2**j*a
        y = (3**w*a+B)//2**d
        assert y % 2 and (y-y0) % 3**(k+w) == (3**w*(a-a0)//2**d) % 3**(k+w)
        assert 2**(n+d)*(y+1) == 3**(k+w)*s+3**w*F+2**n*(B+2**d-3**w)
        assert 4*(z+1)*3**k < (x+1)*2**(j+2+k)*9
    return h, j, ceros, m


def comprobar_padres(ruta, D):
    with ruta.open(encoding="utf-8") as f:
        padres = [int(s.split()[0]) for s in f if s.strip()]
    assert len(set(padres)) == len(padres) == 6800
    assert {x % 9 for x in padres} == {0, 1, 3, 6, 7}
    assert all(x % 4 == 3 and 0 < x < 589824 for x in padres)
    assert len({x % 65536 for x in padres}) == 1360
    for b in [0, 1, 3, 6, 7]:
        grupo = [r for r in padres if r % 9 == b]
        assert len(grupo) == 1360
        resultados = []
        for r in grupo:
            t0 = ((2**(D-16)-1)*r)//589824
            resultados.append(probar(r, t0, D, False))
        for t0 in (0, 2**(D-16)-1):
            probar(grupo[0], t0, D, True)
        assert len(set((h, j) for h, j, _, _ in resultados)) == 1
        ceros = [c for _, _, c, _ in resultados]
        h, j = exponente(grupo[0])
        print("grupo", b, len(grupo), h, j, min(ceros), max(ceros), sep=",")


def entropia(a, b, m, n):
    # 1-H_2(a/b)>m/n, tras elevar a la potencia bn.
    return 2**(b*(n-m))*(a**a*(b-a)**(b-a))**n > b**(b*n)


def margenes():
    assert 2**1585 > 3**1000
    assert 107*575*1585 < 98*10**6
    assert entropia(23, 40, 1, 64)
    assert entropia(9, 50, 20, 64)
    assert 9*20*50 < 8*128*9
    assert 2**(1+6*8)*3**(2*8) < 3**(6*8)
    assert 2**11 < 3**7
    assert 8*1585+1000+585 < 16*1000
    print("margenes", "enteros", "correctos", sep=",")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--padres", type=Path, required=True)
    parser.add_argument("--bits", type=int, required=True)
    parser.add_argument("--largo", type=int, required=True)
    op = parser.parse_args()
    assert 16 <= op.bits and 1 <= op.largo <= 20
    margenes()
    enumerar(op.largo)
    comprobar_padres(op.padres, op.bits)


if __name__ == "__main__":
    main()
