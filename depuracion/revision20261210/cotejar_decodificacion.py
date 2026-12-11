"""Compara por separado la ley ternaria, el reloj mínimo y la decodificación."""
import argparse
from fractions import Fraction
from itertools import product
from math import log


def niveles(hasta, p):
    """Suma las colas geométricas completas por el periodo de 2 módulo 3^r."""
    leyes = [{0: Fraction(1)}]
    minimos = [{0: (0, ())}]
    for r in range(1, hasta + 1):
        modulo = 3**r
        periodo = 2 * 3**(r - 1)
        masas = {}
        candidatos = {}
        for g in range(1, periodo + 1):
            factor = pow(2**g, -1, modulo)
            masa = p * (1 - p)**(g - 1) / (1 - (1 - p)**periodo)
            for y, prob in leyes[-1].items():
                z = (1 + 3*y) * factor % modulo
                masas[z] = masas.get(z, 0) + masa * prob
                t, sufijo = minimos[-1][y]
                palabra = t + g, (g,) + sufijo
                if z not in candidatos or palabra < candidatos[z]:
                    candidatos[z] = palabra
        assert sum(masas.values()) == 1
        assert set(masas) == set(candidatos)
        leyes.append(masas)
        minimos.append(candidatos)
    return leyes, minimos


def numerador(palabra):
    valor = 0
    for i, g in enumerate(palabra):
        valor = 2**g * valor + 3**i
    return valor


def resto_palabra(palabra):
    modulo = 3**len(palabra)
    return numerador(palabra) * pow(2**sum(palabra), -1, modulo) % modulo


def cotejar(hasta, letras, p):
    leyes, minimos = niveles(hasta, p)
    anterior = Fraction(1)
    for r in range(1, hasta + 1):
        exito = sum(p**r * (1-p)**(t-r) for t, _ in minimos[r].values())
        assert 0 < exito <= anterior
        anterior = exito
        for z, (t, palabra) in minimos[r].items():
            assert resto_palabra(palabra) == z
            assert sum(palabra) == t
            assert minimos[r-1][resto_palabra(palabra[1:])][1] == palabra[1:]
        for palabra in product(range(1, letras+1), repeat=r):
            z = resto_palabra(palabra)
            t = sum(palabra)
            assert minimos[r][z] <= (t, palabra)
            conjunto = p**r*(1-p)**(t-r) / leyes[r][z]
            cadena = Fraction(1)
            for i, g in enumerate(palabra):
                k = r-i
                previo = ((2**g*z-1) // 3) % (3**(k-1))
                assert (2**g*z-1) % 3 == 0
                assert previo == resto_palabra(palabra[i+1:])
                factor = p*(1-p)**(g-1)*leyes[k-1][previo] / leyes[k][z]
                assert 0 < factor <= 1
                cadena *= factor
                z = previo
            assert cadena == conjunto
        h = -log(p) - (1/float(p)-1)*log(1-p)
        entropia = -sum(float(q)*log(q) for q in leyes[r].values())
        print(f'p={p}, r={r}: {len(leyes[r])} residuos, éxito óptimo {float(exito):.8f}, '
              f'entropía condicional {r*h-entropia:.8f} nats, {letras**r} productos exactos.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hasta', type=int, required=True)
    parser.add_argument('--letras', type=int, required=True)
    parser.add_argument('--sesgos', nargs='+', type=Fraction, required=True)
    args = parser.parse_args()
    if args.hasta < 1 or args.letras < 1 or not all(0 < p < 1 for p in args.sesgos):
        parser.error('Use profundidades y alfabetos positivos, y sesgos entre cero y uno.')
    for sesgo in args.sesgos:
        cotejar(args.hasta, args.letras, sesgo)
