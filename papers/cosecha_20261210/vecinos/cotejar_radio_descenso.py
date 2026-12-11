"""Cotejos enteros del radio antes del primer descenso bajo el mapa atajo."""
import argparse
from fractions import Fraction
from math import comb, factorial


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def ejemplo(m):
    x = m
    objetivos = {}
    while x >= m:
        assert x not in objetivos
        objetivos[x] = len(objetivos)
        x = paso(x)
    visitas = []
    for distancia in range(1, 5):
        x = m-distancia
        vistos = set()
        while x not in objetivos and x not in vistos:
            vistos.add(x)
            x = paso(x)
        visitas.append((len(vistos), objetivos[x], x) if x in objetivos else None)
    return len(objetivos), visitas


def carrera(m, t, h):
    valores = [m-d for d in range(5)]
    impares = [0]*5
    palabras = [0]*5
    llega = [False]*4
    desciende = False
    for j in range(t+4+h):
        if j == t+3:
            c = (0, 1, 2, 3)
            assert len({(valores[i], impares[i]) for i in c[1:]}) == 1
            assert impares[0]-impares[1] == 2
            assert impares[0]-impares[4] >= t//3-2
        desciende |= valores[0] < m
        for i in range(1, 5):
            if not desciende and (valores[i], impares[i]) == (valores[0], impares[0]):
                llega[i-1] = True
        if j == t+3+h:
            break
        for i, x in enumerate(valores):
            impar = x % 2
            if j >= t+3:
                palabras[i] = 2*palabras[i]+impar
            impares[i] += impar
            valores[i] = paso(x)
    assert llega[0] == llega[1] == llega[2]
    return (llega[0], llega[3], desciende), palabras


def clases(t, h):
    # Con m > 6·3^plazo las comparaciones físicas tienen su signo afín definitivo.
    periodo = 8*2**h
    base = periodo*(6*3**(t+3+h)+1)
    for sector in (3, 7):
        resto = next(u for u in range(1, 8, 2) if 3**(t-2)*u % 8 == sector)
        conteos = [0]*3
        palabras = [set() for _ in range(5)]
        for k in range(2**h):
            m = 2**t*(base+resto+8*k)-1
            resultado, bits = carrera(m, t, h)
            assert carrera(m+2**t*periodo, t, h) == (resultado, bits)
            for i, palabra in enumerate(bits):
                palabras[i].add(palabra)
            for i, indicador in enumerate(resultado):
                conteos[i] += indicador
        assert all(len(conjunto) == 2**h for conjunto in palabras)
        print(f't={t} h={h} sector={sector}, tres/cuarto/descenso: {conteos} de {2**h}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rampas', nargs='+', type=int, default=[3, 8, 12, 16])
    parser.add_argument('--plazo', type=int, default=8)
    args = parser.parse_args()
    if min(args.rampas) < 3 or args.plazo < 0:
        parser.error('Se requieren t ≥ 3 y plazo ≥ 0.')
    for t in args.rampas:
        clases(t, args.plazo)
    for m, fecha, puntos in [(104191, 59, [676694]*3+[None]),
                             (14381055, 29, [147594764]*3+[20755514])]:
        descenso, visitas = ejemplo(m)
        assert (descenso, [v[2] if v else None for v in visitas]) == (fecha, puntos)
        print(f'm={m}, descenso={descenso}, visitas (alumno, candidato, valor)={visitas}')
    for t in [100, 512]:
        minimo = (43*t+19)//20
        cola = Fraction(sum(comb(4*t, j) for j in range(minimo, 4*t+1)), 2**(4*t))
        print(f't={t}, triple cola binomial unilateral: {float(3*cola):.9g}')
    assert 32**20 > 27**20*3**3 and 8*32**100 > 9*27**100*3**15
    assert sum(Fraction(144, 25)**k/factorial(k) for k in range(20)) > 300


if __name__ == '__main__':
    main()
