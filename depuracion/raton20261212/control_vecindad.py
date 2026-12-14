"""Cotejo de los dos relojes en vecinos binarios de P y de los exponentes."""

import argparse
from dirigir_siete import dirigir, iterar
from retirar_fases import avanzar, candidato


def posiciones(x, h):
    for _ in range(h+1):
        yield x
        x = avanzar(x, 1)


def cortos(x, y, h):
    return not set(posiciones(x, h)).isdisjoint(posiciones(y, h))


def trayecto(x, limite):
    cota = x
    for i, y in enumerate(posiciones(x, limite)):
        cota = max(cota, y)
        if y == 1:
            return i, cota
    raise ValueError("El camino superó el límite de comprobación")


def fila(j):
    return (27*9**j << 54)-16180


def testigos(limite, alturas, copias):
    for x, n, bits in ((2828, 148, 34), (fila(12), 872, 120)):
        assert x % 27 == 20
        datos = [trayecto(candidato(x, d), limite) for d in range(8)]
        print("P, primer tiempo en 1, máximo de las ocho órbitas", x,
              [i for i, _ in datos], max(y for _, y in datos))
        assert all(i <= n and y < 2**bits for i, y in datos)
        for d in range(8):
            assert avanzar(candidato(x, d), n) == (1 if d else 2)
    total = 0
    for a in alturas:
        if a < 30:
            continue
        for t in copias:
            x = 2828+(27*t << a)
            for d in range(1, 8):
                assert not cortos(x, candidato(x, d), a-30)
                total += 1
    print("Exclusiones en 2828, por candidato", total)


def indices(bits, copias, tope):
    for n in (0, 1, 9, 12):
        x, y = (3**(a+2*n)-1 for a in (32, 36))
        print("j, dos salidas (valor, peso) en 500", n, iterar(x, 500), iterar(y, 500))
        for m in bits:
            if 36+2*n+2*(m+3)+1 > 2**(m+1):
                continue
            h = m+3
            a, p = iterar(x, h)
            b, q = iterar(y, h)
            estable = (a, p) == (b, q+4)
            for t in copias:
                j = n+(t << m)
                if j > tope:
                    continue
                u = 3**(32+2*j)-1
                assert cortos(u, 81*u+80, h) == estable
                if n == 12:
                    v = fila(j)
                    for d in range(1, 8):
                        assert not cortos(v, candidato(v, d), m+57)
    assert avanzar(3**50-1, 333) == avanzar(3**54-1, 490) == 1


def cerca(x, m, copias):
    k = candidato(x, 7).bit_length()
    if m < k:
        return 0
    h = (m-k)//2
    a, p = iterar(x, h)
    total = 0
    for d in range(1, 8):
        b, q = iterar(candidato(x, d), h)
        for t in copias:
            y = x+(27*t << m)
            assert 3**h*(candidato(x, d)+1) <= 27*t*2**m
            assert cortos(y, candidato(y, d), h) == ((a, p) == (b, q+2*d))
            total += 1
    return total


def superior(x, m):
    y = candidato(x, 1)
    a, p = iterar(x, m)
    b, q = iterar(y, m)
    w, l, _, _, _ = dirigir(a, b, 27*3**p, 27*3**(q+2))
    t = w+(1 << l)
    v = x+(27*t << m)
    assert t > 0 and v % 27 == x % 27
    assert avanzar(v, m+l) == avanzar(candidato(v, 1), m+l)
    assert m+l <= 23*m+100
    return m+l


def main():
    p = argparse.ArgumentParser()
    for campo in ("alturas", "bits", "copias"):
        p.add_argument("--"+campo, type=int, nargs="+", required=True)
    for campo in ("limite", "cantidad", "tope"):
        p.add_argument("--"+campo, type=int, required=True)
    a = p.parse_args()
    if min(a.alturas+a.bits) < 0 or min(a.copias) < 1 or min(a.cantidad, a.tope, a.limite) < 1:
        p.error("Alturas y bits no negativos, los demás parámetros positivos.")
    testigos(a.limite, a.alturas, a.copias)
    indices(a.bits, a.copias, a.tope)
    for m in a.alturas:
        total = sum(cerca(27*k+20, m, a.copias) for k in range(a.cantidad))
        print("m, equivalencias, plazo construido de 2828", m, total, superior(2828, m))


if __name__ == "__main__":
    main()
