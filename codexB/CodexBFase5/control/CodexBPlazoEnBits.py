"""R595–602. Fechas de reunión y cotas en una lista finita de récords."""
from pathlib import Path
import runpy

base = runpy.run_path(str(Path(__file__).with_name("CodexBRecordsYVecinos.py")))
T, ficha = base["T"], base["ficha"]


def pasos(n):
    t, w = 0, 0
    vistos = {}
    while n not in vistos:
        assert t < 10000
        vistos[n] = t, w
        n, t, w = T(n), t+1, w+n % 2
    assert 1 in vistos
    return vistos


def log(n):
    assert n > 0
    return n.bit_length()-1


def delay(t):
    return (24*max(0, t)+64)//65


def comprueba(x, y, radio, A, B):
    todo = []
    for z in A.keys() & B.keys():
        d, a = A[z]
        k, b = B[z]
        assert 3**a*x <= 2**d*z
        assert 3**b*y <= 2**k*z
        assert 2**d*(z+1) <= 3**a*(x+2**(d-a))
        assert 2**k*(z+1) <= 3**b*(y+2**(k-b))
        assert 2*(a-b)-(d-k) < 4
        D, L, C = max(d, k), log(y), log(90*(radio+2))
        assert L <= D+abs(k-d)+C <= 2*D+C
        assert k != d or L <= d+3
        assert k > d or L <= d+4
        assert L <= D+delay(k-d)+C
        assert 65*L <= 89*D+65*C+64
        todo.append((D, x, d, k, z, a, b))
    assert todo
    return min(todo), len(todo)


def filas(N, radio):
    alto = -1
    m = p = num = 0
    print("n, V, log entero, cota R602, menor plazo, x, d, k, lugar, peso x, peso V")
    for n in range(1, N+1):
        if n % 3 == 0:
            continue
        u = ficha(n)[3]
        if u <= alto:
            continue
        alto = u
        y = T(n)
        if y < 117*(radio+1):
            continue
        B = pasos(y)
        pares = []
        for x in range(y//9-radio, y//9+radio+1):
            dato, total = comprueba(x, y, radio, pasos(x), B)
            pares.append(dato)
            m += total
            p += 1
        num += 1
        minimo = min(pares)
        cota = max(0, (65*(log(y)-log(90*(radio+2)))-64+88)//89)
        assert cota <= minimo[0]
        print(n, y, log(y), cota, *minimo)
    print("Límite, radio, récords incluidos, pares, lugares de reunión", N, radio, num, p, m)


if __name__ == "__main__":
    filas(100000, 10)
