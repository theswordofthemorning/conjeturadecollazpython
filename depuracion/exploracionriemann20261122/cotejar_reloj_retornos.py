"""Retornos precisos en el atajo. Verificación finita con enteros."""
import argparse
from bisect import bisect_left
from collections import defaultdict
from fractions import Fraction
from itertools import product

from cotejar_franjas import atajo


def tramo(semilla, tope):
    valores = []
    vistos = set()
    x = semilla
    while x not in vistos and len(valores) <= tope:
        vistos.add(x)
        valores.append(x)
        x = atajo(x)
    return valores


def cercano(x, y, q):
    return 4*q*abs(x-y) <= min(x, y)


def entradas(valores, base, q, r):
    clases = defaultdict(list)
    for i in range(1, len(valores)-r):
        x = valores[i]
        if base <= x < 3*base and not base <= valores[i-1] < 3*base:
            celda = 4*q*(x-base)//base
            assert 0 <= celda < 8*q
            clases[celda, x%2**r].append(i)
    return clases


def cotejar_clases(valores, base, q, r, horizonte):
    clases = entradas(valores, base, q, r)
    longitud = len(valores)-1
    sin_testigo = 0
    testigos = []
    for indices in clases.values():
        sin_testigo += 1
        for i, j in zip(indices, indices[1:]):
            for s in range(r+1):
                assert cercano(valores[i+s], valores[j+s], q)
            if j-i > horizonte:
                sin_testigo += 1
            else:
                testigos.append((i, j))
    assert horizonte*sin_testigo <= len(clases)*(horizonte+longitud)
    return testigos


def separacion(q):
    # Distancia de hp al entero más cercano >1/(2q) para 1<=h<q.
    a = 0
    for h in range(1, q):
        if 3**a < 2**h:
            a += 1
        centro = 2**(2*q*h)
        assert 3**(2*q*(a-1)+1) < centro < 3**(2*q*a-1)


def ventanas_cortas(valores, q):
    # Contraste directo del coste que exigiría cada coincidencia corta.
    cuenta = 0
    for i, x in enumerate(valores):
        impares = 0
        for h, y in enumerate(valores[i+1:i+q], 1):
            impares += valores[i+h-1]%2
            if cercano(x, y, q):
                # ρ=y·2^h/(x·3^s) ≥ 3^(1/(4q)).
                assert (y*2**h)**(4*q) >= 3*(x*3**impares)**(4*q)
                cuenta += 1
                break
    return cuenta


def coste_minimo(palabra, periodos):
    largo = len(palabra)
    coste = [0]+[largo+1]*largo
    for i in range(largo):
        for periodo in periodos:
            for fase in range(len(periodo)):
                j = i
                while j < largo and palabra[j] == periodo[(fase+j-i)%len(periodo)]:
                    j += 1
                    coste[j] = min(coste[j], coste[i]+1)
    return coste[-1]


def comprobar_fragmentos(palabra, k, periodos):
    coste = coste_minimo(palabra, periodos)
    distintas = len({palabra[i:i+k] for i in range(len(palabra)-k+1)})
    assert distintas <= sum(map(len, periodos))+(coste-1)*(k-1)
    return coste


def longitud_creciente(valores):
    extremos = []
    for x in valores:
        i = bisect_left(extremos, x)
        if i == len(extremos):
            extremos.append(x)
        else:
            extremos[i] = x
    return len(extremos)


def comprobar_cadenas(valores, q):
    a = longitud_creciente(valores)
    d = longitud_creciente([-x for x in valores])
    assert a*d >= len(valores)
    m = len(valores)-1
    impares = sum(x%2 for x in valores[:-1])
    # Para verificar con enteros la cota con V=log₃(max/min):
    # 3^((L−1)Q−M) ≤ ((max/min)*ρ)^(2Q²).
    escala = Fraction(max(valores), min(valores))
    correccion = Fraction(valores[-1]*2**m, valores[0]*3**impares)
    base = escala*correccion
    exponente = (max(a, d)-1)*q-m
    if exponente > 0:
        assert 3**exponente*base.denominator**(2*q*q) <= base.numerator**(2*q*q)
    return a, d


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--semillas', type=int, default=1024)
    args = parser.parse_args()
    if args.semillas < 1:
        parser.error('Se requiere al menos una semilla.')
    for q in (3, 8, 19, 65, 84):
        separacion(q)
    periodos = ((0,), (1,), (1, 0), (1, 1, 0))
    for w in product((0, 1), repeat=8):
        for k in (2, 3, 4):
            comprobar_fragmentos(w, k, periodos)
    total = 0
    for n in range(1, args.semillas+1):
        valores = tramo(n, 120)
        total += ventanas_cortas(valores, 8)
        comprobar_cadenas(valores, 3)
        for base in (3, 27, 243):
            cotejar_clases(valores, base, 8, 1, 12)
    print(f'{args.semillas} trayectos, Q=8: {total} fechas con retorno antes de Q (contadas por semilla).')
    print('Separación comprobada para Q=3,8,19,65,84. Fragmentos cotejados en las 256 palabras de ocho bits.')
    excepcion = tramo(4617, 46)
    assert excepcion[15] == min(excepcion) == 103 and excepcion[46] == 4616
    assert cercano(4617, 4616, 84) and ventanas_cortas(excepcion, 84) > 0
    print('Excepción real Q=84: 4617 llega a 4616 en 46 pasos, con mínimo impar 103 en la fecha 15.')
    valores = tramo(15811, 240)
    assert (1,85) in cotejar_clases(valores, 19683, 19, 4, 84)
    for i in (1, 85):
        print(f'Fecha {i}:', valores[i:i+5])
    a, d = comprobar_cadenas(valores[1:86], 8)
    print(f'85 valores entre entradas, subsecuencias máximas creciente y decreciente: {a}, {d}.')
    palabra = tuple(x%2 for x in valores[1:85])
    k = max(valores[1:86]).bit_length()
    assert len(set(palabra[i:i+k] for i in range(85-k))) == 85-k
    print(f'84 pasos entre entradas: {comprobar_fragmentos(palabra, k, periodos)} fragmentos mínimos en el diccionario 0, 1, 10, 110; k={k}.')


if __name__ == '__main__':
    main()
