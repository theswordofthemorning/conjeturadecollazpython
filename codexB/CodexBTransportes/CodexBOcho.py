"""Codex B. Diferencias compatibles con una reunión con ocho pares.
Control inverso, cotas por energía y orden en el representante.
Python 3.10 o posterior. El archivo de padres se lee como dato.
"""
import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import floor, ceil
from pathlib import Path

N, B, M = 389, 8, 589824
EXCEPCION = (208639, 2, 185455, 2, 12, 3, 6)


def paso(x):
    return x//2 if x % 2 == 0 else (3*x+1)//2


def ruta(x, j):
    signos = []
    for _ in range(j):
        signos.append(x % 2)
        x = paso(x)
    return x, signos


def padres(fichero):
    filas = [int(s.split()[0]) for s in fichero.read_text().splitlines()]
    assert len(set(filas)) == len(filas) == 6800
    assert min(filas) == 27 and max(filas) < M
    assert set(x % 9 for x in filas) == {0, 1, 3, 6, 7}
    assert Counter(Counter(x % 65536 for x in filas).values()) == {5: 1360}
    return filas


def inversos(x, j, z, w):
    """Todos los visitantes sin límite de pares que tienen precio a fecha j."""
    pendientes = [(z, 0, 0)]
    while pendientes:
        y, d, p = pendientes.pop()
        a, b = 2**d*3**w, 2**j*3**p
        if a < b or (a == b and y < x):
            yield d, p, y
        # d-p no puede disminuir y vale como máximo j-w+1.
        if d-p < j-w+1:
            pendientes.append((2*y, d+1, p))
        if p < w+2 and y % 3 == 2:
            pendientes.append(((2*y-1)//3, d+1, p+1))


def primera_fila(filas):
    # Toda reunión a una fecha anterior persistiría a fecha 16.
    for r in filas:
        z, bits = ruta(r, 16)
        assert next(inversos(r, 16, z, sum(bits)), None) is None
    print('Padres sin pase a fecha 16, sin tope de pares', len(filas))


def inicios(x, e):
    # La diferencia entre relojes es 1 si e=1 y 3 si e=2.
    k = 2*e-1
    lam = Fraction(2**k, 3**e)
    centro = lam*(x+1)-1
    for y in range(ceil(centro-lam*B/2), floor(centro+lam*(B-e+1)/2)+1):
        assert y > 0
        z = y
        p = 0
        for i in range(1, 17+k):
            p += z % 2
            z = paso(z)
            if i-p > B or 2**i*3**e > 3**p*2**k:
                break
        else:
            a, bits = ruta(x, 16)
            u, v = bits.count(0), 16+k-p
            g = sum(bits)-p+e
            assert g == v-u-(e-1)
            d = 3**max(0, -g)*(a+1)-3**max(0, g)*(z+1)
            yield x, e, y, g, d, u, v


@lru_cache(None)
def atras(a, b):
    """Posibles D con a y b pares pendientes, permitiendo relleno al final."""
    if a == b == 0:
        return frozenset([0])
    g = a-b
    valores = set()
    for i, k in ((0, 0), (0, 1), (1, 0)):
        aa, bb = a-1+i, b-1+k
        if min(aa, bb) < 0:
            continue
        h = aa-bb
        den = 3**(i+max(-h, 0)-max(-g, 0))
        assert den in (1, 3)
        for nuevo in atras(aa, bb):
            num = 2*nuevo-3**max(0, -h)*(1-i)+3**max(0, h)*(1-k)
            if num % den:
                continue
            d = num//den
            assert (i-d) % 2 == k
            # Cualquier racha de dos impares se invierte por d -> 2d/3.
            while d not in valores:
                valores.add(d)
                if d % 3:
                    break
                d = 2*d//3
    return frozenset(valores)


def filtro(filas, salida):
    intentos = Counter()
    casos = []
    tabla = []
    for x in filas:
        for e in (1, 2):
            for fila in inicios(x, e):
                _, _, y, g, d, u, v = fila
                intentos[e] += 1
                a, b = B-(e-1)-u, B-v
                if min(a, b) < 0:
                    continue
                assert a-b == g
                tabla.append(fila)
                if d in atras(a, b):
                    casos.append(fila)
    print('Prefijos con el piso de visitante para e=1 y e=2', intentos[1], intentos[2])
    print('Estados tras el presupuesto de pares de x', len(tabla))
    print('Posibles llegadas tras la prueba inversa', casos)
    assert casos == [EXCEPCION]
    if salida:
        salida.write_text(''.join(' '.join(map(str, r))+'\n' for r in sorted(tabla)))
    # Dos pasos más bastan para agotar todas las prolongaciones posibles.
    x, e, y, g, d, u, v = casos[0]
    for n in (1, 2):
        posibles = []
        for t in range(2**n):
            sitio, bx = ruta(x+M*t, 16+n)
            rival, by = ruta(y+2**19*t, 19+n)
            a, b = 7-bx.count(0), 8-by.count(0)
            d = 3**max(0, b-a)*(sitio+1)-3**max(0, a-b)*(rival+1)
            assert not (a == b and d == 0)
            if min(a, b) >= 0 and d in atras(a, b):
                posibles.append((t, a, b, d))
                if n == 2:
                    assert 2**21*9 > 8*3**sum(by)
        assert posibles == ([(0, 3, 1, 2)] if n == 1 else [(2, 2, 0, -3)])
        print('Único resto, presupuestos y diferencia tras', n, 'pasos', posibles)
    # Un ejemplo si se ignora el piso del visitante.
    encontrados = []
    for t in range(16):
        X, Y = x+M*t, y+2**19*t
        for i in range(17, 21):
            a, bx = ruta(X, i)
            b, by = ruta(Y, i+3)
            if a == b and sum(by) == sum(bx)+2 and by.count(0) <= B:
                encontrados.append((i, t, X, Y, bx[16:]))
    assert encontrados == [(20, 6, 3747583, 3331183, [0]*4)]
    X, Y = encontrados[0][2:4]
    V, by = ruta(Y, 21)
    assert 2**21*9 > 8*3**sum(by) and V == 2532475
    assert sum(by) == 13
    assert ruta(V, 2) == (ruta(X, 20)[0], [1, 1])
    assert 2**2*3**13 < 2**20*3**2
    print('Candidato descartado en fecha 21 del visitante', X, Y, V)
    print('Filas de longitudes inversas con a fijo y b de 0 a 8')
    for a in range(9):
        print(a, *(len(atras(a, b)) for b in range(9)))


def orden(filas):
    # En pendiente estricta e<=0, la mayor razón para cada q=-e
    # usa el primer exponente m con 2**m>3**q.
    maximos = []
    lam = Fraction(0)
    for m in range(N+1):
        lam = max(lam, max((Fraction(3**q, 2**m) for q in range(m+1)
                           if 3**q < 2**m), default=Fraction(0)))
        maximos.append(lam)
    assert lam == Fraction(3**200, 2**317) and lam < Fraction(199, 200)
    assert Fraction(8, 9) < maximos[16]
    # E_j <= j/2+1/2, aun cuando j es la primera bajada de pendiente.
    assert Fraction(199, 200)*(39001+195) < 39001
    chicos = [x for x in filas if x < 39000]
    excepciones, fechas = [], []
    for r in chicos:
        z, w = r, 0
        for j in range(N+1):
            if j >= 16:
                energ = Fraction(2**j*(z+1), 3**w)
                if maximos[j]*energ >= r+1:
                    excepciones.append((r, j))
                    assert all(y < r for d, p, y in inversos(r, j, z, w))
                if 2**j > 3**w:
                    fechas.append(j)
                    break
            w += z % 2
            z = paso(z)
    assert len(fechas) == len(chicos) == 441 and max(fechas) == 135
    assert excepciones == [(27, j) for j in range(27, 60)]
    print('Orden hasta fecha', N, 'para cualquier presupuesto de pares')
    print('Padres pequeños', len(chicos), 'última primera bajada de pendiente', max(fechas))
    print('Fechas revisadas por inversión literal en 27', len(excepciones))


if __name__ == '__main__':
    assert __debug__
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('padres', type=Path)
    p.add_argument('--tabla', type=Path)
    args = p.parse_args()
    lista = padres(args.padres)
    primera_fila(lista)
    filtro(lista, args.tabla)
    orden(lista)
