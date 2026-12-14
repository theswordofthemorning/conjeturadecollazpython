"""Primeras llegadas arbitrariamente largas dentro de cajas mínimas."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from capturar_20261213 import fila
from control_cajas import U, D, E, CIERRES, ESQUINAS, camino

RETORNO = (2, 1)
FINALES = [RETORNO]+CIERRES
MULT = Fraction(3**34, 2**54)
ARRANQUE = Fraction(3**39, 2**58)


def piezas():
    datos = {}
    for h, r in [U, D, E]+FINALES:
        bucle = (h, r) not in FINALES
        ruta = list(camino(h, r))
        marcas = [i for i, k, c, *_ in ruta if (k, c) == (1, -1)]
        assert marcas == ([1, h-1] if bucle else [1])
        i, k, c, p, q, x, y = ruta[-2 if bucle else -1]
        if bucle:
            assert p+1 == q and y == 3*x-1
        else:
            assert p == q and x-y in (0, -1)
        corte = ruta[:i]
        menor = [min(Fraction(3**a[l], 2**a[0]) for a in corte) for l in (3, 4)]
        cima = max(Fraction(3**max(a[3:5]), 2**a[0]) for a in corte)
        if (h, r) == E:
            assert menor[0] >= Fraction(17, 16) and menor[1] >= Fraction(1, 4) and cima < 2400
        elif bucle:
            assert min(menor) >= Fraction(1, 32) and cima < 316
        else:
            assert min(menor) >= Fraction(3, 512) and cima < 5400
        print('pieza', h, 'pasos y peso añadidos', i-1, p,
              'mínimos y máximo', *menor, cima)
        datos[h, r] = (i-1, p, (r+1)//2, x)
    assert Fraction(37, 40) < MULT < 1 and 14 < ARRANQUE < 15
    assert 192*MULT <= ARRANQUE**2*MULT < 192
    assert 2*MULT**8 > 1 > 2*MULT**9
    assert (2*MULT)**54*MULT**431 > 1 and 9**152 < 2**484
    return datos


def componer(lista, datos):
    n, i, m, a = 1, 1, 0, 1
    for pieza in lista:
        l, s, v, z = datos[pieza]
        u = (v-a)*pow(3, -m, 1 << l) % (1 << l)
        n += u << i
        delta = a+3**m*u-v
        assert delta % (1 << l) == 0
        a = z+3**s*(delta >> l)
        i += l
        m += s
    return n, i, m, a


def bloques(cantidad):
    w = ARRANQUE**2*MULT
    largos = []
    for _ in range(cantidad):
        w *= 2*MULT
        g = 0
        while w >= 192:
            w *= MULT
            g += 1
        assert g in (7, 8) and 192*MULT <= w < 192
        largos.append(1+g)
    return largos


def revisar(lista, datos, esquina):
    n, h, s, sitio = componer(lista, datos)
    a, b = 1, 1
    maxk = maxc = 0
    f = cabe = True
    cuenta = 0
    anterior = 0
    for i, k, c, p, q, x, y in camino(h, n):
        while anterior < max(p, q):
            anterior += 1
            a *= 3
        b *= 2
        f = f and 3**p > b
        cabe = cabe and a <= (b << 20)
        if (k, c) == (1, -1):
            cuenta += 1
        maxk = max(maxk, k)
        maxc = max(maxc, abs(c))
    assert (maxk, maxc) == esquina
    assert abs(x-y) == int(lista[-1] == RETORNO)
    assert cuenta == len(lista) and p == q == s and sitio in (x, y)
    return n, h, f, cabe


def tablero(hasta):
    datos = piezas()
    for cantidad in range(1, hasta+1):
        largos = bloques(cantidad)
        print('bloques, largos', cantidad, largos)
        for final, esquina in zip(FINALES, [(7, 3563)]+ESQUINAS):
            observaciones = {}
            distribuidas = 0
            fechas = set()
            for indices in combinations(range(sum(largos)), cantidad):
                secuencia = [D]*sum(largos)
                for i in indices:
                    secuencia[i] = U
                lista = [E, E, D]+secuencia+[final]
                n, h, f, c = revisar(lista, datos, esquina)
                fechas.add(h)
                assert n not in observaciones
                observaciones[n] = f, c
                if all(sum(largos[:j]) <= i < sum(largos[:j+1]) for j, i in enumerate(indices)):
                    distribuidas += 1
                    assert f and c
            assert len(fechas) == 1
            punto = fila('empalmes', cantidad, h, observaciones)
            ambas = len(punto['ambas'])
            print('final h total F C ambas repartidas', final[0], h, len(observaciones),
                  len(punto['formula'])+ambas, len(punto['copa'])+ambas, ambas, distribuidas)
            yield punto


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, choices=(1, 2, 3), required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    filas = list(tablero(args.hasta))
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in filas),
                              encoding='utf-8')
