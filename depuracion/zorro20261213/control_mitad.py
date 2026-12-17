"""Cobertura de residuos e inyecciones en el último cuarto. Todo en enteros."""
import argparse
from collections import Counter
from itertools import combinations

from control_persistencia import elegido, hoja, valor
from control_regreso_total import exigir, paso


def construir():
    # Las dos primeras posiciones impares son 0 y 2. S vale 3+4 al arrancar.
    nivel = {2: {7: 5}}
    for r in range(3, 9):
        nuevo = {}
        anteriores = {}
        for j in range(2*r-2, 52-2*(8-r)):
            anteriores.update(nivel.get(j-2, {}))
            m = 3**(r+4)
            nuevo[j] = {(3*s+(1 << j)) % m: v+(1 << j) for s, v in anteriores.items()}
        nivel = nuevo
    tabla = {}
    for j, cifras in nivel.items():
        tabla.update(cifras)
        if j >= 49:
            print("cobertura", j, len(tabla), 2*3**11-len(tabla))
    exigir(all((u in tabla) == (u % 3 != 0) for u in range(3**12)), len(tabla))
    for u, v in tabla.items():
        exigir(v % 16 == 5 and v.bit_count() == 8 and not v & (v << 1) and v < 2**52, v)
        posiciones = [i for i in range(52) if v >> i & 1]
        exigir(sum(3**(7-i)*2**p for i, p in enumerate(posiciones)) % 3**12 == u, v)
    return tabla


def directo(tabla):
    # Combinaciones de seis posiciones, sin usar la recurrencia de residuos.
    vistos = bytearray(3**12)
    n = 0
    for a, b, c, d, e, f in combinations(range(4, 47), 6):
        suma = (7*729 + (243 << a) + (81 << (b+1)) + (27 << (c+2))
                + (9 << (d+3)) + (3 << (e+4)) + (1 << (f+5)))
        vistos[suma % 531441] = 1
        n += 1
    exigir(sum(vistos) == len(tabla) and all(vistos[u] for u in tabla), n)
    print("combinaciones", n, sum(vistos))


def palabra(tabla, r, u):
    if r == 8:
        return tabla[u % 3**12]
    inicio = 53+5*(r-9)
    j = next(i for i in range(inicio, inicio+4) if (u-2**i) % 9 in (3, 6))
    exigir((u-2**j) % 9 in (3, 6), (u, j))
    return palabra(tabla, r-1, (u-2**j)//3)+(1 << j)


def escala(b, n):
    k = 0
    while b << k <= n:
        k += 1
    exigir(n < b << k <= 2*n, b)
    return k


def control_simple(tope):
    casos = Counter()
    for d in range(1, tope+1):
        L = 524288*d
        for b in range(2, 27*d+1, 3):
            q = 18+escala(b, 27*d)
            y = b << q
            j, = [j for j in range(18) if (y-2**j-6) % 27 == 0]
            l = (y-2**j-6)//27
            x = 9*l+2
            exigir(L//2 <= l < L and q >= j+2 and x >> j > 1 and (x >> j) % 4 == 1, b)
            for _ in range(q):
                x = paso(x)
            exigir(x == b, (b, x))
            casos[j] += 1
    print("mitad", tope, sum(casos.values()), len(casos))


def colocar(tabla, b, d, lado):
    base, resto = (81, 20) if lado else (9, 2)
    L = 2**65*d
    r = 8
    q = 64+escala(b, base*3**r*d)
    while 4*(b << q) <= 3*base*3**r*L:
        q += 2
        r += 1
    exigir(8 <= r <= 10 and b << q <= base*3**r*L, (b, q))
    v = palabra(tabla, r, (b << q)-3**r*resto)
    exigir(v.bit_count() == r and not v & (v << 1) and v.bit_length() <= 62, v)
    x = b
    for i in reversed(range(q)):
        if v >> i & 1:
            x, z = divmod(2*x-1, 3)
            exigir(not z and x > 1 and x % 4 == 1, (x, i))
        else:
            x *= 2
    k = (x-resto)//base
    exigir(3*L <= 4*k < 4*L and valor(2*k+lado) == x and elegido(2*k+lado), k)
    exigir(x % 16 == 1 and x % 81 == resto and hoja(x) == hoja(b), x)
    t = (2*x-1)//3
    exigir(hoja(t) == t and 3*t+1 == 2*x and x % 24 == 17, t)
    if lado:
        exigir(t == 54*k+13 and t > 81*(L//2-1)+20, k)
    a = x
    for i in range(q):
        exigir(a % 2 == (v >> i & 1), a)
        a = paso(a)
    exigir(a == b, (a, b))
    return r, k


def controlar(tope, completo):
    control_simple(tope)
    tabla = construir()
    if completo:
        directo(tabla)
    for lado in (0, 1):
        cuenta = Counter()
        n = (81 if lado else 9)*3**8
        for b in range(2, n+1, 3):
            r, _ = colocar(tabla, b, 1, lado)
            cuenta[r] += 1
        for d in [2, 9, 2**60+1]:
            for b in [2, n*d-1, n*d//3-1, 2*n*d//3-1]:
                colocar(tabla, b, d, lado)
        print("cuarto", lado, sum(cuenta.values()), *[cuenta[r] for r in (8, 9, 10)])


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("tope", type=int)
    analizador.add_argument("--completo", action="store_true")
    opciones = analizador.parse_args()
    controlar(opciones.tope, opciones.completo)
