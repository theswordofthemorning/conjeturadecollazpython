"""Contraste literal hasta 28 y contraste en sentido inverso hasta 389."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import sys

C = F(5, 8)
J, W, H = 28, 19, 23
S, K, U, B = 64, 40, 16, 256
N = 2**(J-16)


def T(x):
    return (3*x+1)//2 if x % 2 else x//2


def secuencia(z, w):
    e = F()
    for j in range(16, J+1):
        yield z, w, e
        if z % 2 == 0:
            e += F(2**j, 3**w)
        w += z % 2
        z = T(z)


def signos():
    tabla = Path('CodexBCdf.bin').read_bytes()
    assert len(tabla) == 34*(B+2)*48
    i = 0
    for z in (2, 1):
        for w in range(10, 27):
            coste = Counter()
            for q in range(N):
                y, k, e = z+3*q, w, 0
                pendiente = False
                for j in range(16, J):
                    if 3**(k-1) < 2**j < 3**k:
                        pendiente = True
                    if y % 3 == 1 and pendiente:
                        if not y % 2:
                            break
                        pendiente = False
                    if y % 2 == 0:
                        e += U*2**j//3**k
                    k += y % 2
                    y = T(y)
                    if 3**k <= 2**(j+1):
                        break
                else:
                    if k >= W:
                        coste[min(e, B+1)] += 1
            c = 0
            for r in range(B+2):
                c += coste[r]
                assert c == int.from_bytes(tabla[i:i+48], sys.byteorder), (z, w, r)
                i += 48
    print('Sufijos con aviso, recorridos literales', 34*N)


def cola(seq, arriba):
    _, _, e = seq[H-16]
    b = (e*S).__ceil__() if arriba else int(e*S)
    yield H, seq[H-16][1], b
    for j in range(H, J):
        z, w, _ = seq[j-16]
        if z % 2 == 0:
            k = F(2**j*S, 3**w)
            b += k.__ceil__() if arriba else int(k)
        w += z % 2
        if b > K or 3**w <= 2**(j+1):
            return
        yield j+1, w, b


def llega(seq, arriba):
    return any(j == J and w >= W for j, w, _ in cola(seq, arriba))


def base():
    # Operar sobre enteros reales, no sobre diferencias entre dos rutas.
    X = []
    for t in range(N):
        x = 65536*(4+9*t)-1
        for _ in range(16):
            x = T(x)
        X.append(x)
    A = [list(secuencia(x, 16)) for x in X]
    Y = [[list(secuencia((x+1)//3**g-1, 16-g)) for g in range(1, 7)] for x in X]
    p = 2**(H-16)
    bruta = riesgo = neta = 0
    utiles = set()
    for t in range(p):
        rivales = {0, 1, 2, 3, 4, 5}
        for j in range(17, H+1):
            x, w, e = A[t][j-16]
            if 3**w <= 2**j or e > C:
                break
            v = {}
            dentro = True
            for r in sorted(rivales):
                y, u, a = Y[t][r][j-16]
                if a > C or 3**u <= 2**j:
                    continue
                if w <= u and 0 <= 3**(u-w)*(x+1)-(y+1) < 2**(u-w):
                    dentro = False
                    break
                v[u, y] = r
            if not dentro:
                break
            rivales = set(v.values())
        else:
            b = sum(llega(A[q], True) for q in range(t, N, p))
            c = sum(llega(Y[q][r], False) for q in range(t, N, p) for r in rivales)
            bruta += b
            riesgo += c
            if b > c:
                utiles.add(t)
                neta += b-c
    salida = Path('CodexBBase.txt').read_text().splitlines()
    assert [int(l.split()[1]) for l in salida[:4]] == [len(utiles), bruta, riesgo, neta]
    print('Base literal', len(utiles), bruta, riesgo, neta)
    pref = Counter()
    for j in range(16, H):
        for t in {t % 2**(j-16) for t in utiles}:
            _, w, e = A[t][j-16]
            pref[j, w, int(e*S)] += 1
    for t in range(N):
        if t % p not in utiles:
            continue
        for j, w, b in cola(A[t], False):
            if t < 2**(j-16):
                pref[j, w, b] += 1
    n, e = Counter(), Counter()
    for (j, w, b), v in pref.items():
        n[j, w] += v
        e[j, w] += b*v
    real = [tuple(map(int, l.split())) for l in Path('CodexBPrefijos.txt').read_text().splitlines()]
    assert sorted(real) == sorted((j, w, n[j, w], e[j, w]) for j, w in n)
    print('Momentos literales', len(real))


def largas():
    # Recurrencia hacia atrás con los cuatro estados. El saldo usa avance.
    def totales(W):
        a = [(int(w >= W),)*4 for w in range(391)]
        f = {}
        for j in range(388, 0, -1):
            p = next(w for w in range(j+2) if 3**w > 2**j)
            r = p-1
            if r >= 11 and 3**p > 2**(j+1):
                assert 2**(j-1) < 3**r < 2**j
                f[r, j] = a[p][0]
            b = [(0,)*4]*391
            for w in range(p, j+1):
                libre = a[w][2]+a[w+1][0]
                aviso = a[w][3]+a[w+1][1]
                uno = a[w][0]+a[w+1][0]
                debe = a[w+1][0]
                b[w] = (aviso if w == p else libre, aviso, debe if w == p else uno, debe)
            a = b
        return f
    t, v = totales(248), totales(249)
    filas = Path('CodexBLargas.txt').read_text().splitlines()
    assert len(t) == len(v) == len(filas)
    for l in filas:
        r, j, x, y = map(int, l.split()[:4])
        assert t.pop((r, j)) == x+y and v.pop((r, j)) == y
    print('Relojes largos, dos recuentos por fecha', len(filas))


if __name__ == '__main__':
    assert __debug__
    if sys.argv[1] == '28':
        signos()
        base()
    else:
        assert sys.argv[1] == '389'
        largas()
