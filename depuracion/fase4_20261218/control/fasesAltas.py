"""Ventana de potencias y precio de las primeras bandas, con enteros."""
from argparse import ArgumentParser
from fractions import Fraction
from math import comb


def fases(limite):
    # Si el cociente está entre 1 y 2, a=floor(log_2(3^b)).
    vecinos = [(b, k) for b in range(13) for k in range(20)
               if 350000*(1 << k) <= 368676*3**b
               and 350000*3**b <= 368676*(1 << k)]
    assert vecinos == [(0, 0), (12, 19)]
    assert (1 << 1054) < 3**665
    assert 1024254*3**665 <= 1024300 << 1054
    assert 1024100 << 21565 <= 1024254*3**13606
    assert 3**13606 < 1 << 21565
    assert 61*10241*10243 <= 64*10**8
    print("cerca,hasta_12_19", *vecinos, sep=",")
    print("B,a,delta_B,delta_a,elegido")
    y = 1
    previsto = (277, 439)
    anterior = (0, 0)
    for b in range(1, limite+1):
        y *= 3
        a = y.bit_length()-1
        if 10241 << a < 10000*y <= 10243 << a:
            assert 3**b == y
            assert b-anterior[0] <= 13606 and b <= previsto[0]
            elegir = b == previsto[0]
            if elegir:
                assert a == previsto[1]
                i, j = (665, 1054) if 10**6*y <= 1024254 << a else (13606, 21565)
                previsto = b+i, a+j
            print(b, a, b-anterior[0], a-anterior[1], int(elegir), sep=",")
            anterior = b, a
    assert previsto[0] > limite


def hacia_delante(j, k):
    # Estado al leer el prefijo de i bits, primero impar.
    fila = {1: 1}
    for i in range(2, k+1):
        nueva = {}
        for w, n in fila.items():
            for a in (w, w+1):
                if (10000 << i) <= (10241*3**a << j):
                    nueva[a] = nueva.get(a, 0)+n
        fila = nueva
    return sum(fila.values())


def por_caidas(j, k):
    # Resta las extensiones de los primeros fallos a partir de
    # todas las palabras de peso final w. El peso de un primer
    # fallo sólo puede ser el mínimo que sobrevivió el paso anterior.
    fallos = []
    w = 1
    vivos = 1 << (k-1)
    for i in range(2, k+1):
        if (1 << i)*10000 > 10241*3**w*(1 << j):
            n = comb(i-1, w-1)
            for a, v, anteriores in fallos:
                n -= anteriores*comb(i-a, w-v)
            assert n >= 0
            fallos.append((i, w, n))
            vivos -= n << (k-i)
            w += 1
    return vivos


def literal(j, k):
    cantidad = 0
    for r in range(1, 1 << k, 2):
        x, f, g = r, 10000, 10241 << j
        for _ in range(k):
            f *= 2
            if x % 2:
                g *= 3
                x = 3*x+1
            x //= 2
            if f > g:
                break
        else:
            cantidad += 1
    return cantidad


def bandas(metodo, control):
    contar = {"vivos": hacia_delante, "fallos": por_caidas}[metodo]
    print("banda,j_pasos,palabras,aportacion")
    suma = Fraction()
    for j in range(1, 17):
        for k in range(1, control+1):
            assert contar(j, k) == literal(j, k)
        k = j+62
        n = contar(j, k)
        aporte = Fraction(200*n, 3721 << (k+j))
        suma += aporte
        print(j, k, n, aporte, sep=",")
    print("dieciseis", suma, sep=",")
    suma += Fraction(5, 201 << 16)
    print("con_cola", suma, sep=",")
    assert 2020*suma < 1
    suma *= Fraction((1 << 71)+3, 1 << 71)**2
    assert 2000*suma < 1
    print("incluye_extremos", suma, sep=",")


def ejecutar():
    p = ArgumentParser()
    p.add_argument("--fases", type=int)
    p.add_argument("--metodo", choices=("vivos", "fallos"))
    p.add_argument("--literal", type=int)
    a = p.parse_args()
    if a.fases is not None and a.metodo is None and a.literal is None:
        assert a.fases >= 277
        fases(a.fases)
    elif a.fases is None and a.metodo and a.literal is not None:
        assert 1 <= a.literal <= 20
        bandas(a.metodo, a.literal)
    else:
        p.error("Usar --fases o bien --metodo y --literal.")


if __name__ == "__main__":
    ejecutar()
