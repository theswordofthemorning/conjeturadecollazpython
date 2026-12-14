"""Permutar bloques de primer retorno interior sin enumerar todas las clases."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from math import comb
from pathlib import Path

from control_cajas import E, U, D, CIERRES, ESQUINAS, camino
from control_empalmes import MULT, ARRANQUE, bloques, piezas, revisar

INICIAL = ARRANQUE**2*MULT
TOPE = 6144
MINIMOS = (Fraction(6561, 512), 32*MULT)


def extremos():
    for pieza, factor in [(D, MULT), (U, 2*MULT)]:
        ruta = list(camino(*pieza))[:-1]
        p = [Fraction(3**a, 2**i) for i, _, _, a, *_ in ruta]
        q = [Fraction(3**b, 2**i) for i, _, _, _, b, *_ in ruta]
        assert factor/min(p) == MINIMOS[0]
        assert factor/min(q) == MINIMOS[1]
        assert factor*(1 << 20)/max(p+q) == TOPE
    assert (2*MULT)**8 < TOPE/max(MINIMOS)


def transiciones(largo, numero):
    # Tras t letras, u de ellas U, el nivel no depende de las posiciones.
    w = INICIAL
    for t in range(1, largo+1):
        w *= MULT
        yield {u: (w.numerator << u, w.denominator) for u in
               range(max(0, numero+t-largo), min(numero, t)+1)}


def contar(largo, numero, guardar=False):
    conteos = {(0, True, True): 1}
    rastros = []
    for t, nivel in enumerate(transiciones(largo, numero), 1):
        siguientes = Counter()
        padres = {}
        minimo = MINIMOS[t % 2]
        for (u, f, c), n in conteos.items():
            for letra in (0, 1):
                if u+letra not in nivel:
                    continue
                a, b = nivel[u+letra]
                exito = a*minimo.denominator >= b*minimo.numerator
                nuevo = (u+letra, f and exito, c and a <= b*TOPE)
                siguientes[nuevo] += n
                if guardar:
                    padres.setdefault(nuevo, []).append(((u, f, c), 'DU'[letra]))
        rastros.append(padres)
        conteos = siguientes
    assert sum(conteos.values()) == comb(largo, numero)

    def deshacer(t, clave):
        if t == 0:
            yield ''
            return
        for anterior, letra in rastros[t-1].get(clave, []):
            for prefijo in deshacer(t-1, anterior):
                yield prefijo+letra

    fallos = list(deshacer(largo, (numero, False, False))) if guardar else []
    return conteos, fallos


def extremos_del_corte():
    print('u, primer d con descenso de pendiente, último d sobre el máximo')
    for u in range(10):
        valores = [INICIAL*(2*MULT)**u*MULT**d for d in range(73)]
        bajos = [d for d, w in enumerate(valores) if w < MINIMOS[(d+u) % 2]]
        altos = [d for d, w in enumerate(valores) if w > TOPE]
        print(u, min(bajos, default=None), max(altos, default=None))


def comprobar_diez(fallos, datos):
    candidatos = {'D'*25+'U'*j+'D'+'U'*(9-j)+'D'*46 for j in range(10)}
    assert len(fallos) == 10 and set(fallos) == candidatos
    for j, palabra in enumerate(sorted(candidatos)):
        bucles = [E, E, D]+[U if x == 'U' else D for x in palabra]
        for pieza, esq in zip(CIERRES, ESQUINAS):
            n, h, f, c = revisar(bucles+[pieza], datos, esq)
            assert not f and not c
            bajo = alto = pendiente = exceso = None
            for i, _, _, p, q, x, y in camino(h, n):
                if x < n and bajo is None:
                    bajo = i
                if max(x, y) > n << 20 and alto is None:
                    alto = i
                if 3**p < 1 << i and pendiente is None:
                    pendiente = i
                if 3**max(p, q) > 1 << (i+20) and exceso is None:
                    exceso = i
            assert bajo == pendiente == 1471 and alto == exceso == (1988 if j == 9 else 2042)
            print('j h bits del origen, descenso y exceso reales', j, h, n.bit_length(), bajo, alto)


def medir(hasta):
    datos = piezas()
    extremos()
    extremos_del_corte()
    print('bucle largo total F C ambas huecos')
    for m in range(1, hasta+1):
        l = sum(bloques(m))
        cuenta, fallos = contar(l, m, m == 9)
        a = cuenta[m, True, True]
        f = a+cuenta[m, True, False]
        c = a+cuenta[m, False, True]
        z = cuenta[m, False, False]
        total = comb(l, m)
        h = 255+54*l-m
        print(m, l, total, f, c, a, z)
        if m == 9:
            comprobar_diez(fallos, datos)
        yield dict(serie='permutaciones', fecha='2026-12-13', indice=m, plazo=h,
                   total=total, formula=f, copa=c, ambas=a)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, choices=range(1, 15), required=True)
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    datos = list(medir(args.hasta))
    if args.salida:
        args.salida.write_text(''.join(json.dumps(f, separators=(',', ':'))+'\n' for f in datos),
                               encoding='utf-8')
