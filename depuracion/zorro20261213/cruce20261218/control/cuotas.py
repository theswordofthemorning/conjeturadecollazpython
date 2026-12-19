"""Contraste de las entradas a potencia 4/5 con recorridos hacia delante.

Se acotan los logaritmos por debajo con enteros. Los relojes se obtienen
aplicando el mapa clásico hasta el impar de destino, inclusive en b=1.
"""
from argparse import ArgumentParser
from csv import writer
from fractions import Fraction
from pathlib import Path


LOG_DOS = 10**12*sum(Fraction(2, i*3**i) for i in range(1, 26, 2))//1


def log_inferior(x, y):
    # 10^12 ln(x/y) por defecto. Truncamos la serie 2 atanh(p/q).
    assert x >= y > 0
    bits = (x//y).bit_length()-1
    base = y << bits
    p, q = x-base, x+base
    assert 0 <= 3*p <= q
    termino = 2*10**12*p//q
    total = LOG_DOS*bits
    for i in range(1, 26, 2):
        total += termino//i
        termino = termino*p*p//(q*q)
    return total


def reloj(x, h, meta):
    a = x
    impares = pasos = 0
    while a > h:
        assert a % 2 == 1 and impares < x.bit_length()*4
        a = 3*a+1
        impares += 1
        pasos += 1
        while a % 2 == 0:
            a //= 2
            pasos += 1
    assert a == meta
    return impares, pasos


def rama(a, k):
    pila = [(a, 0, 0, 0)]
    vistos = set()
    while pila:
        x, r, s, saldo = pila.pop()
        if (1 << s) >= (3**r << (5*k)):
            continue
        assert a <= x < (a << (5*k)) and x % 2 == 1 and x % 3 != 0
        assert 2*r+saldo <= s and r < 15*k and x not in vistos
        assert (r, r+s) == reloj(x, a, a)
        tiempo = log_inferior(x-1, a-1)
        assert (r+s)*10**17 <= 1042818*tiempo and r*10**17 <= 347606*tiempo
        vistos.add(x)
        yield x
        for e in range(1, 13):
            v = (x << e)-1
            if saldo+e >= 2 and v % 3 == 0 and v % 9 != 0:
                pila.append((v//3, r+1, s+e, min(saldo+e-2, 7)))
    assert 224*len(vistos) >= 1 << (4*k)


def situar(x, n):
    e = ((9*n-1)//x).bit_length()-1
    assert e >= 11
    candidatos = []
    for i in range(3, 9):
        y, u = divmod((x << i)-1, 3)
        z, v = divmod((y << (e-i))-1, 3)
        if u == v == 0:
            candidatos.append(z)
    z, = candidatos
    assert n < 3*z and z < n and z % 2 and z >= x << (e-4)
    assert reloj(z, x, x) == (2, 2+e)
    return z


def comprobar(b, h, k, n):
    t = 0
    while True:
        t += 1
        a, r = divmod((b << t)-1, 3)
        assert t <= 6+h.bit_length()
        if r == 0 and a > h and a % 3:
            break
    assert a <= 32*h
    vistos = set()
    maximos = [0, 0]
    for x in rama(a, k):
        z = situar(x, n)
        assert z not in vistos
        vistos.add(z)
        i, j = reloj(z, h, b)
        assert 10**17*i <= 347606*log_inferior(z, h)
        assert 10**17*j <= 1042818*log_inferior(z, b)
        maximos = [max(i, maximos[0]), max(j, maximos[1])]
    return b, h, k, n, a, len(vistos), *maximos


def probar(alturas, tope, salida):
    assert LOG_DOS == 693147180559
    assert tope > 0 and alturas and min(alturas) > 0
    caminos = filas = 0
    with salida.open("w") as f:
        tabla = writer(f, lineterminator="\n")
        tabla.writerow(["b", "H", "k", "N", "raiz", "entradas", "max_S", "max_C"])
        for h in alturas:
            for b in sorted({1, max(a for a in range(1, h+1, 2) if a % 3)}):
                for k in range(1, tope+1):
                    menor = h << (5*k+13)
                    for n in (menor, menor+1, 4*menor-1):
                        datos = comprobar(b, h, k, n)
                        caminos += datos[5]
                        filas += 1
                        tabla.writerow(datos)
    print("Casos", filas, "caminos contrastados", caminos)


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--alturas", nargs="+", type=int, required=True)
    p.add_argument("--tope", required=True, type=int)
    p.add_argument("--salida", type=Path, required=True)
    probar(**vars(p.parse_args()))
