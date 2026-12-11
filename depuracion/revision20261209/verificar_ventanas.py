"""Decodificación de cargas en octavas, brechas de escala y coste inverso."""

from argparse import ArgumentParser
from array import array
from bisect import bisect_right
from fractions import Fraction as F
from math import factorial

from verificar_frontera import imponer_clases


ANCLAS = (1, 85, 5, 17, 19, 250817)


def contadores_directos(n):
    x, e, o = n, 0, 0
    while x != 1 and e+o < 10000:
        if x % 2:
            x = 3*x+1
            o += 1
        else:
            x //= 2
            e += 1
    assert x == 1
    return e, o


def comprobar_anclas():
    residuos = []
    for n in ANCLAS:
        e, o = contadores_directos(n)
        residuos.append(F(1 << e, n*3**o))
        assert n % 3
    cocientes = [y/x for x,y in zip(residuos, residuos[1:]+[F(4,3)])]
    assert all(x > 1 for x in cocientes)
    mayor = F(82332427790995606199171259, 77371252455336267181195264)
    assert max(cocientes) == cocientes[-1] == mayor < F(1065, 1000)
    return mayor


def contar_octavas(bits):
    assert contadores_directos(1) == (0, 0)
    limite = 1 << bits
    es = array('H', [0])*limite
    os = array('H', [0])*limite
    tres = [1]
    ventanas = {}
    for n in range(2, limite):
        y, e, o = n, 0, 0
        while y >= n and e < 2000:
            if y % 2:
                y = 3*y+1
                o += 1
            y //= 2
            e += 1
        assert 0 < y < n
        es[n], os[n] = e+es[y], o+os[y]
        b = n.bit_length()-1
        proporcion = 1 << (es[n]-b)
        while tres[-1] <= proporcion:
            tres.append(3*tres[-1])
        indice = bisect_right(tres, proporcion)-1
        assert indice == os[n], n
        if n % 257 == 1:
            assert (es[n], os[n]) == contadores_directos(n)
        if n % 6 == 5 and 1000*n < 1065*(1 << b) and es[n]-2*os[n] == -12:
            ventanas[b] = ventanas.get(b,0)+1
    return ventanas


def comprobar_cota_externa():
    # Sólo valida la aritmética posterior al récord citado por Weaver.
    t = F(50667, 10**6)+F(949, 3*(1 << 20))
    p = F(1 << 61, 993*3**32)
    superior = sum(t**i/factorial(i) for i in range(7)) + t**7/factorial(7)/(1-t/8)
    assert p*superior < F(13187,10000)
    assert F(4,3)/F(13187,10000) > F(1011,1000)


def representante(u, periodo):
    # Mayor representante estrictamente menor que uno en u*periodo^Z.
    while u >= 1:
        u /= periodo
    while u*periodo < 1:
        u *= periodo
    return u


def octava_nucleo(u, periodo):
    u = representante(u, periodo)
    total = F(0)
    while u >= F(1,2):
        total += 2*u
        u /= periodo
    return total


def acumulado(u, periodo):
    return representante(u, periodo)*periodo/(periodo-1)


def comprobar_reagrupacion():
    periodo = F(4,3)
    for fase in (F(1), F(4,3), F(3,4), F(9,8), F(5,4), F(2)):
        for residuo in (F(1), F(5,4)):
            u = fase/residuo
            assert octava_nucleo(u, periodo) == 2*acumulado(u, periodo)-acumulado(2*u, periodo)
            suma = sum(octava_nucleo((1 << b)*u, periodo)/(1 << (b+1)) for b in range(9))
            assert suma + acumulado(512*u, periodo)/512 == acumulado(u, periodo)
    # Dos núcleos distintos: primero se suman relojes con período multiplicativo
    # tres. La cuenta directa de cargas usa período cuatro tercios.
    for y in (F(1), F(3), F(53,4), F(128), F(257)):
        for q in range(-5,9):
            escala = F(2)**q
            m = 0
            while escala < y:
                m += 1
                escala *= periodo
            while escala/periodo >= y:
                m -= 1
                escala /= periodo
            estados = []
            while escala < 3*y:
                estados.append(q+2*m)
                m += 1
                escala *= periodo
            assert len(estados) <= 4
            for rho in (F(1), F(5,4), F(149999,100000)):
                pesos = sum(octava_nucleo(F(2)**k/(2*y*rho), F(3)) for k in estados)
                assert pesos == octava_nucleo(F(2)**q/(2*y*rho), periodo)


def comprobar_transporte():
    paridades = set()
    for x in (27, 29, 35, 37, 53, 85, 101, 103):
        u = (3*x+1)//2
        paridades.add(u % 2)
        eu, ou = contadores_directos(u)
        p = eu-2*ou-1
        q = p+200
        for r2 in range(4):
            for r3 in range(3):
                n, e, o = imponer_clases(u, p+1, q, 2, r2, 1, r3)
                assert contadores_directos(n) == (eu+e, ou+o)
                assert eu+e-2*(ou+o) == q
                s = e-2
                t = r2
                for _ in range(2):
                    t = (3*t+1)//2 if t%2 else t//2
                impares_prefijo = o-2
                v = t + 3**impares_prefijo*((n-r2)//4)
                dos_f = (u << s)-3-9*v
                assert dos_f >= 2 and dos_f & (dos_f-1) == 0
                factor = F(1 << (s+1), 3**(impares_prefijo+1))
                traslado = r2 + F(4, 3**impares_prefijo)*(F((1 << (s-1))-dos_f-3,9)-t)
                assert n == factor*x+traslado
    assert paridades == {0, 1}


def comprobar_cuatro():
    for u in (0, 1, 140, 18017):
        for i in range(4):
            n = 256*u+99+i
            x, o = n, 0
            for _ in range(8):
                if x % 2:
                    x = 3*x+1
                    o += 1
                x //= 2
            assert (x, o) == (27*u+11, 3)
    assert 35939 % 256 == 99 and 35939 % 6 == 5
    assert all(contadores_directos(n) == (120, 66) for n in range(35939, 35943))


def comprobar_entrada():
    for n, divisiones, impares in ((668845, 91, 45), (1056939, 98, 49),
                                    (22244543, 123, 62), (6590975, 126, 65)):
        x, e, o = n, 0, 0
        while x >= 393216 and e < divisiones:
            if x % 2:
                o += 1
                x = 3*x+1
            e += 1
            x //= 2
        assert x == 250817 and (e+88, o+44) == (divisiones, impares)
        assert (divisiones, impares) == contadores_directos(n)
        assert F(1252, 1000) < F(1 << divisiones, n*3**impares) < F(1253,1000)


def comprobar_obstruccion():
    l = 1 << 35
    assert F(l, 2**41*3*41)*F(3,2) == F(1,5248) < F(1,4096)
    assert 3**12 > 2**19
    a = F(694,1000)
    assert sum(a**i/factorial(i) for i in range(6)) > 2
    assert F(l*19, 12*41)/a > 1910000000
    # Ejemplos sin aproximar logaritmos en el coste inverso.
    for n in (3, 7, 27, 993, 250817):
        e, o = contadores_directos(n)
        x, s, j = n, e, o
        defecto = F(0)
        while x > 1:
            if x % 2:
                defecto += F(3**(j-1), 1 << s)
                j -= 1
                x = 3*x+1
            s -= 1
            x //= 2
        assert s == j == 0 and 1-defecto == F(3**o*n, 1 << e)


def verificar(bits):
    mayor = comprobar_anclas()
    comprobar_reagrupacion()
    comprobar_transporte()
    comprobar_cota_externa()
    comprobar_obstruccion()
    comprobar_entrada()
    comprobar_cuatro()
    ventanas = contar_octavas(bits)
    print(f"Decodificación entera verificada para todos los comienzos 1 <= n < 2^{bits}.")
    print(f"Mayor hueco entre seis anclas y el período: {mayor} < 1.065.")
    print("Ventanas [2^b, 1.065*2^b) con carga -12 y n = 5 mod 6:")
    for b in range(13,bits):
        print(f"  b={b}: {ventanas.get(b,0)}")
    return ventanas


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bits", type=int, choices=range(3, 23), default=20)
    verificar(parser.parse_args().bits)
