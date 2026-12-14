"""Control entero de la separación y del primer plazo en vecinos de P."""

import argparse
from itertools import product
from dirigir_siete import iterar
from retirar_fases import candidato


def directo(n, h):
    impares = 0
    for i in range(h + 1):
        yield n, impares
        if n & 1:
            impares += 1
            n = 3*n + 1
        n >>= 1


def separacion(limite):
    # Para cada potencia de tres, sólo las potencias de dos adyacentes
    # pueden maximizar menor / (mayor - menor).
    mejor, par = 0, None
    tres = 1
    for r in range(1, limite + 1):
        tres *= 3
        piso = tres.bit_length() - 1
        for l in {min(piso, limite), min(piso + 1, limite)}:
            a, b = sorted([1 << l, tres])
            techo = (b - 1)//(b - a)
            if techo > mejor:
                mejor, par = techo, (l, r)
    return mejor, par


def explorar(k, a, b, p, q):
    # Conservar una pendiente unitaria, eliminando potencias comunes de 3.
    # Cada nodo representa todos los enteros de un residuo módulo 2^j.
    def visitar(j, z, x, y, u, w):
        resto = k - j
        g = w - u
        if abs(g) > resto:
            return None
        menor, mayor = (x, y) if g >= 0 else (y, x)
        razon = 3**abs(g)
        delta = 6*(mayor - razon*menor)
        if delta < -(1 << resto) or delta > razon << resto:
            return None
        if j == k:
            assert x == y and u == w
            return z
        for bit in (0, 1):
            s = x + bit*3**u
            t = y + bit*3**w
            i, l = s & 1, t & 1
            r = visitar(j + 1, z + (bit << j), (s*(1 + 2*i) + i)//2,
                        (t*(1 + 2*l) + l)//2, u + i, w + l)
            if r is not None:
                return r
        return None

    m = min(p, q)
    return visitar(0, 0, a, b, p - m, q - m)


def contraste(tope):
    cuenta = 0
    for k, a, b, g in product(range(tope + 1), range(4), range(4), range(-3, 4)):
        p, q = max(0, -g), max(0, g)
        buenos = []
        for v in range(1 << k):
            x, u = iterar(a + 3**p*v, k)
            y, w = iterar(b + 3**q*v, k)
            if x == y and u + p == w + q:
                buenos.append(v)
        z = explorar(k, a, b, p, q)
        assert (z in buenos) if buenos else (z is None)
        cuenta += 1
    print("Comparaciones con todos los residuos, incluidos los ceros", cuenta)


def controlar(x, m, k, factores, brecha):
    a, p = iterar(x, m)
    assert brecha*(1 << (m + k - 1))*candidato(x, 7) < 3**m
    ganadores = []
    for d in range(1, 8):
        b, q = iterar(candidato(x, d), m)
        q += 2*d
        assert explorar(k - 1, a, b, p, q) is None
        z = explorar(k, a, b, p, q)
        if z is not None:
            ganadores.append((d, z, min(p, q)))
    assert ganadores
    d, z, u = ganadores[0]
    copias = []
    for c in factores:
        modulo = 1 << k
        t = z*pow(c*3**u, -1, modulo) % modulo or modulo
        copias.append(t)
        for r in (t, t + modulo):
            y = x + (c*r << m)
            assert c % 27 or y % 27 == 20
            h = m + k
            izq = list(directo(y, h))
            der = list(directo(candidato(y, d), h))
            assert izq[-1][0] == der[-1][0] and izq[-1][1] == der[-1][1] + 2*d
            visitados = {valor for valor, _ in izq[:-1]}
            for salto in range(1, 8):
                assert visitados.isdisjoint(valor for valor, _ in directo(candidato(y, salto), h - 1))
    print(m, k, [d for d, _, _ in ganadores], copias)


def comprobar_indice(x, m):
    s = m - 57
    a, p = iterar(x, m)
    fila = []
    for d, k in [(3, 21 + m%2), (1, 40 + m%2)]:
        b, q = iterar(candidato(x, d), m)
        q += 2*d
        assert explorar(k - 1, a, b, p, q) is None
        z = explorar(k, a, b, p, q)
        assert z is not None
        modulo = 1 << k
        divisor = 1 << (s + 3)
        base = 27*9**12
        potencia = pow(9, 1 << s, divisor*modulo)
        coeficiente, resto = divmod(potencia - 1, divisor)
        assert resto == 0 and coeficiente % 2
        t = z*pow(base*3**min(p, q)*coeficiente, -1, modulo) % modulo
        assert 0 < t < modulo and s + 3 >= k
        for w in [t, t + modulo]:
            # Calcular solamente el residuo de la potencia exponencial.
            r, resto = divmod(pow(9, w << s, divisor*modulo) - 1, divisor)
            assert resto == 0 and r == coeficiente*w % modulo
            v = base*r
            y = x + (v << m)
            izq, u = iterar(y, m + k)
            der, h = iterar(candidato(y, d), m + k)
            assert izq == der and u == h + 2*d
        fila.append((d, k, t))
    print(s, fila)


def principal():
    parser = argparse.ArgumentParser()
    parser.add_argument("--alturas", nargs="+", type=int, required=True)
    parser.add_argument("--factores", nargs="+", type=int, required=True)
    parser.add_argument("--prueba", type=int, required=True)
    parser.add_argument("--limite", type=int, required=True)
    args = parser.parse_args()
    assert all(c > 0 and c % 2 for c in args.factores)
    assert args.prueba >= 0 and args.limite >= 8192
    brecha, par = separacion(args.limite)
    print("Menor D hasta", args.limite, "y exponentes (dos, tres)", brecha, par)
    assert args.limite != 8192 or brecha == 22907
    contraste(args.prueba)
    for x, n in [(2828, 148), ((27*9**12 << 54) - 16180, 872)]:
        print("Origen", x, "columnas m, exceso, saltos alineados, t para C en", args.factores)
        for m in args.alturas:
            if m >= n:
                controlar(x, m, 10 if n == 148 else 21 + m%2, args.factores, 32768)
    print("Índices Y, columnas s y (d, exceso sobre m, residuo de t)")
    for m in args.alturas:
        if m >= 872:
            comprobar_indice((27*9**12 << 54) - 16180, m)


if __name__ == "__main__":
    principal()
