"""Codex B. Saldo inferior simultáneo en todos los niveles ternarios."""
from collections import Counter
from fractions import Fraction as F
from math import ceil, floor
from pathlib import Path
import sys

J, C, CORTE, H = 389, F(5, 8), 18, 200
A = (1, 4, 5, 7, 8)
Q, M, U, B = 3**14, 2**373, 1024, 16384
DELTA = F(65536, 3**17)
CAP = F(140, 10**9)


def ppb(x, arr=False):
    n = (ceil if arr else floor)(x*10**21)
    return f'{n//10**12}.{n%10**12:012d}'


def cruce(q):
    """Suma por nivel de los caminos inversos que cruzan por primera vez."""
    vivas = {q: 1}
    cuenta = Counter()
    for l in range(1, H+1):
        b = Counter()
        for w, n in vivas.items():
            b[w] += n
            if 3**(w+1) <= 2**(CORTE+l):
                b[w+1] += n
            elif w+1 > 16:
                cuenta[w+1] += n
        vivas = b
    c = sum(F(n, 3**(w-q)) for w, n in cuenta.items())
    r = F(sum(n*3**(w+q) for w, n in vivas.items()), 4**(CORTE+H))
    assert 0 <= c+r <= F(3**(2*q), 4**CORTE)
    return c, r


def cola():
    c = CORTE+1
    L = F(2**c, 9)
    return F(4, 3)/L**2 + (F(J+c+1-248-2, 2)+DELTA+C)/L


def alta():
    pesos = {q: cruce(q) for q in range(2, 12)}
    assert 3**11 < 2**CORTE < 3**12
    v = Counter()
    vistos = set()
    with open('CodexBCruces.txt', 'w') as f:
        for q, (c, r) in pesos.items():
            print(q, c, r, file=f)
    for linea in Path('CodexBAltas.txt').read_text().splitlines():
        a, q, n, cuenta, ceros, eliminados, nulos, suma = map(int, linea.split())
        assert (a, q) not in vistos and n == 3**(q-2)
        vistos.add((a, q))
        assert 0 <= nulos == ceros*ceil(CAP*M) <= suma <= cuenta*ceil(CAP*M)
        assert eliminados >= 0
        v[a] += F(suma, M*n)*sum(pesos[q])
    assert vistos == {(a, q) for a in A for q in pesos}
    return v


def lectura():
    tabla = Path('CodexBTabla16.bin').read_bytes()
    b = (B+2)*48
    assert len(tabla) == b*33*4
    antigua = Path('CodexBCdf.bin').read_bytes()
    assert len(antigua) == b*34
    for i, c in enumerate((0, 2)):
        assert tabla[(c*33+10)*b:(c*33+27)*b] == antigua[i*17*b:(i+1)*17*b]

    def acc(c, w, i):
        if i < 0:
            return 0
        j = (c*33+w)*b + min(i, B+1)*48
        return int.from_bytes(tabla[j:j+48], sys.byteorder)
    return acc


def cortas(a, parejas, acc):
    n = m = f = 0
    for l in Path(f'CodexBCol{a}.txt').read_text().splitlines():
        p, g, d, q = map(int, l.split())
        assert p == a
        if d == 0:
            f = F(q, Q)
            continue
        u = F(d*65536, 3**(16+max(0, -g)))
        c = 2*int((-1-d//3**max(0, g)) % 3 == 1)
        lo, hi = max(0, ceil((u-DELTA)*U)-150), floor((u+C)*U)
        if hi >= lo:
            z = acc(c, 16-g, hi)-acc(c, 16-g, min(B, lo-1))
            n += q*z
            m += q*min(z, parejas.get((g, d), z))
    return f, F(n, Q*M), F(m, Q*M)


def main():
    assert __debug__
    a1 = alta()
    cola2 = CAP*cola()
    parejas = {}
    for l in Path('CodexBParejas.txt').read_text().splitlines():
        g, d, hojas, n = map(int, l.split())
        assert 0 <= hojas <= 2**26 and 0 <= n <= M
        parejas[g, d] = n
    assert len(parejas) == 7
    ant = Path('CodexBRacionales.txt').read_text().splitlines()
    beta = F(ant[0].split()[1])-F(ant[1].split()[1])
    assert 0 < beta <= CAP
    acc = lectura()
    print('base_tras_largas_min_ppb', ppb(beta))
    print('cola_max_ppb', ppb(cola2, True))
    print('padre cortas_max_ppb altas_max_ppb b14_min_ppb universal_min_ppb')
    with open('CodexBFracciones.txt', 'w') as f:
        print('cola', cola2, file=f)
        for a, fila in zip(A, ant[2:], strict=True):
            r, fr, an, vieja = fila.split()
            t, n, m = cortas(a, parejas, acc)
            assert int(r) == 65536*a-1 and F(fr) == t and F(an) == n and F(vieja) == beta*t-n
            actual = beta*t-m
            libre = actual-a1[a]-cola2
            print(r, ppb(m, True), ppb(a1[a], True), ppb(actual), ppb(libre))
            print(r, m, a1[a], actual, libre, file=f)
            assert libre > F(1, 10**7)


if __name__ == '__main__':
    main()
