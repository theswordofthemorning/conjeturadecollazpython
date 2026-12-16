"""Comprobar el techo por recuento binomial y por bloques de inversión."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from math import comb
from pathlib import Path

from rachas_sin_tope import negativas
from cola_tres import cola

UNIDAD = 10**12


def arriba(v):
    return (v.numerator*UNIDAD+v.denominator-1)//v.denominator


def binomial(l, corte, antes):
    # Una primera bajada en el impar s sólo puede ocurrir en la fecha d.
    # Descontar por el primer cruce anterior. Se reserva el último impar.
    abiertos = F(81, 4**l)
    salida = F(0)
    primeros = []
    for s in range(1, corte+1):
        d = (3**(s+2)).bit_length()-1-l
        if d > corte:
            break
        if d < s:
            continue
        cuenta = comb(d-1, s-1)
        for i, j, cantidad in primeros:
            cuenta -= cantidad*comb(d-1-i, s-1-j)
        assert cuenta >= 0
        if cuenta:
            primeros.append((d, s, cuenta))
            abiertos -= F(81*3**s*cuenta, 4**(l+d))
            if s > antes:
                salida += F(cuenta, 3**s)
    assert abiertos >= 0
    return abiertos+salida


def bloques(u, p, r, costes, resto):
    # El valor sólo importa módulo 3^p. Por cada nodo con entrada
    # impar posible, contar aparte la rama que consume todos los pares.
    pares = 28-r-p
    if pares < 0:
        return resto[p, r]
    pila = [(u % 3**p, p, pares)]
    total = 0
    while pila:
        v, e, quedan = pila.pop()
        if e == 0:
            assert quedan <= 8
            total += costes[12-quedan]
        elif v % 3:
            total += costes[-e]
            for a in range(v % 3 == 1, quedan, 2):
                w = ((v << (a+1))-1)
                assert w % 3 == 0
                pila.append(((w//3) % 3**(e-1), e-1, quedan-a))
    return total


def cotejo(lab):
    assert 2**23*5**88 < 6**88
    datos = [tuple(map(int, l.split())) for l in (lab/'negativas.txt').read_text().splitlines()]
    assert datos == sorted(negativas(24))
    print('Desvíos negativos, máximo de impares', len(datos), max(i for z, i, r in datos))
    costes = {}
    for l in range(4, 13):
        for antes in (0, 14):
            v = binomial(l, 240, antes)
            assert v == cola(l, 240, antes)
            if antes == 0:
                costes[l] = arriba(v)
    print('Cotas binomiales exactas comprobadas', 18)
    for p in range(1, 20):
        costes[-p] = arriba(F(81, 4**12)*F(16, 15)**p)
    restos = {(p, r): arriba(F(81*4**16, 4**r)*F(4, 15)**p)
              for p in range(13, 20) for r in range(12) if p+r > 28}
    frecuencias = Counter(r for z, s, r in datos if r >= 12)
    conversion = sum(F(t, 4**r) for r, t in frecuencias.items())+F(1, 2**24)
    cortas = [(z, r) for z, s, r in datos if r < 12]
    peor = (0, 0)
    padres = set()
    for linea in (lab/'rachas.txt').read_text().splitlines():
        n, *esperado = map(int, linea.split())
        padres.add(n)
        y, p = n, 2
        for _ in range(16):
            p += y % 2
            y = (3*y+1)//2 if y % 2 else y//2
        calculo = []
        for x, e in ((y, p), (3*y+2, p+1)):
            calculo.append(bloques(x, e, 0, costes, restos))
            calculo.append(sum(bloques(2**r*(x+1)-z, e, r, costes, restos) for z, r in cortas))
            calculo.append(arriba(conversion*81*4**16*F(4, 15)**e))
        assert calculo == esperado
        peor = max(peor, (sum(calculo), n))
    assert len(padres) == 6800 and padres == set(map(int, (lab/'padres18.txt').read_text().split()))
    assert peor[0]*10000 < 4325*UNIDAD
    print('Padres, mayor cota por billón y resto', len(padres), *peor)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--lab', required=True, type=Path)
    cotejo(**vars(p.parse_args()))
