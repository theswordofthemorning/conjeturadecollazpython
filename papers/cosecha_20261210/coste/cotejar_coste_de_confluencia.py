"""Busca el origen óptimo de 3 mod 24 cerca de un entero ternario y una rampa impar."""
import argparse
from fractions import Fraction
from functools import lru_cache

from cotejar_una_progresion_suficiente import paso


@lru_cache(maxsize=None)
def llegada_negativa(d, pares):
    x = -d
    prefijo = reloj = 0
    while pares >= 0 and x != -1:
        if reloj < 3:
            prefijo |= (x % 2) << reloj
        pares -= int(x % 2 == 0)
        x = paso(x)
        reloj += 1
    if pares != 0 or x != -1:
        return None
    return reloj, (prefijo | (7 << min(3, reloj))) % 8


def optima(z, plazo):
    cota = Fraction(90)
    ganadora = None
    examinados = 0
    for a in range(3, 90 * (z + 1), 3):
        if a >= (z + 1) * cota:
            break
        examinados += 1
        b, t, s, prefijo = a, 0, 0, 0
        vistos = set()
        while (b, min(t, 3)) not in vistos:
            if t > plazo:
                raise ValueError(f'Falta certificar la órbita positiva de {a} más allá de {plazo}.')
            vistos.add((b, min(t, 3)))
            if b >= z:
                v, potencia = 0, 1
                while (z + 1) * potencia <= b:
                    potencia *= 3
                    v += 1
                d = (z + 1) * potencia - b
                if d <= 1 << v:
                    costo = Fraction((1 << t) * potencia, 3 ** s)
                    if costo <= cota:
                        final = llegada_negativa(d, v)
                        if final is not None:
                            j, letras = final
                            if (prefijo | (letras << min(t, 3))) % 8 == 3:
                                fila = (costo, a, t + j, j, b, -d, v)
                                if ganadora is None or fila < ganadora:
                                    ganadora, cota = fila, costo
            if t < 3:
                prefijo |= (b % 2) << t
                if (prefijo - 3) % (1 << (t + 1)):
                    break
            s += b % 2
            b = paso(b)
            t += 1
    assert ganadora is not None
    return ganadora, examinados


def primer_representante(z, H, D):
    binario, ternario = 1 << (H + 3), 3 ** (D + 1)
    k = (z + 1) * pow(binario, -1, ternario) % ternario
    return binario * (k + ternario) - 1


def comprobar_fisica(z, fila, presupuesto):
    costo, a, h, j, b, c, v = fila
    x = primer_representante(z, j + 1, h + 2)
    fuente = a + costo * (x - z)
    assert fuente.denominator == 1 and fuente.numerator % 24 == 3
    y, u = x, fuente.numerator
    for _ in range(j):
        y = paso(y)
    for _ in range(h):
        u = paso(u)
    assert y == u
    if h + 2 > presupuesto:
        return False
    menor = None
    y = x
    for _ in range(j + 2):
        nivel = {y}
        for i in range(h + 3):
            for n in nivel:
                if n % 24 == 3 and (menor is None or n < menor):
                    menor = n
            if i < h + 2:
                impares = {(2*n-1)//3 for n in nivel if n % 3 == 2}
                nivel = {2*n for n in nivel} | impares
        y = paso(y)
    assert menor == fuente
    return True


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--anclas', nargs='+', required=True, type=int)
    ap.add_argument('--plazo', type=int, required=True)
    ap.add_argument('--arbol-hasta', type=int, required=True)
    args = ap.parse_args()
    if min(args.anclas) < 1 or any(z % 3 == 0 for z in args.anclas):
        ap.error('Las anclas deben ser enteros positivos coprimos con tres.')
    if min(args.plazo, args.arbol_hasta) < 0:
        ap.error('Los presupuestos deben ser no negativos.')
    for z in args.anclas:
        fila, examinados = optima(z, args.plazo)
        costo, a, h, j, b, c, v = fila
        literal = comprobar_fisica(z, fila, args.arbol_hasta)
        print(f'z={z}, pendiente={costo}, origen de referencia={a}, h={h}, j={j}, '
              f'corte={b}, firmado={c}, pares finales={v}, '
              f'orígenes examinados={examinados}, árbol literal={literal}.')
