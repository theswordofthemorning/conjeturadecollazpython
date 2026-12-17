"""Exact, independent finite graph check. Python 3.10 or newer, no packages."""
import argparse
from array import array
from fractions import Fraction as Q
from math import lcm

from precio_mitad import recorrer
from giros_mitad import parcial, intervalo, atomo
from rango_precio import seleccion, terminales, familias


def comprobar(condicion, detalle):
    if not condicion:
        raise ValueError(detalle)


def bajadas(x):
    # For V, use the ordinary orbit up to its first even term.
    if x % 2 == 0:
        yield x // 2
    else:
        if x > 1 and x % 4 == 1:
            yield (3*x+1) // 4
        y = x
        while y % 2:
            y = (3*y+1) // 2
        if x > 1 and y % 4 == 0:
            yield x // 2
    if x % 3 == 2:
        yield (2*x-1) // 3


def error_uniforme(techo, perdidos):
    masas, resto = parcial(techo.bit_length())
    rectas = [(techo*p/24, q*p/24) for q, p in masas.items()]
    d = lcm(*(v.denominator for par in rectas for v in par))
    datos = [(int(d*a), int(d*b)) for a, b in rectas]
    error = abs(d*len(perdidos)-sum(a for a, b in datos))
    for i, m in enumerate(sorted(perdidos)):
        for x, real in ((m-1, len(perdidos)-i), (m, len(perdidos)-i-1)):
            pronostico = sum(max(0, a-b*x) for a, b in datos)
            error = max(error, abs(d*real-pronostico))
    margen = Q(error, d)+techo*resto/24
    comprobar(margen <= 12*techo.bit_length()**3, techo)
    return -(-1000*margen//1)


def verificar(tope):
    padre = array('I', range(tope+1))

    def raiz(t):
        while padre[t] != t:
            padre[t] = padre[padre[t]]
            t = padre[t]
        return t

    u = cierres = activaciones = 0
    perdidos = []
    muestra = min(16384, tope//2)
    precios = []
    for x in range(2, tope+1):
        hijos = list(bajadas(x))
        raices = sorted({raiz(y) for y in hijos})
        if not hijos:
            u += 1
        if x % 24 != 17:
            comprobar(len(raices) <= 1, ('unexpected merge', x))
        else:
            n = (x-17)//24
            activaciones += 1
            a, b = raiz(16*n+11), raiz(18*n+13)
            comprobar(set(raices) == {a, b}, ('branches', x))
            cierres += int(a == b)
            for lado, m in enumerate((a, b)):
                truncado = recorrer(n, bool(lado))[0]
                comprobar(truncado == (m if 2*m > x else 0), (x, lado, m))
            if a != b:
                m = max(a, b)
                if 2*m > x:
                    perdidos.append(m)
                if m <= muestra and 10*x < 17*m:
                    precios.append((Q(x, m), m))
        if raices:
            padre[x] = raices[0]
            for v in raices[1:]:
                padre[v] = raices[0]
        if x in (2, 16, 17, 41, 209, 4096, 65536, 1048576, tope):
            comprobar(terminales(x) == u, ('U', x))
            print('Y, activations, redundant, losses below 2, error in 0.001 units:',
                  x, activaciones, cierres, len(perdidos), error_uniforme(x, perdidos))
    comprobar(len(precios) == sum(familias(muestra)), ('families', muestra))
    for i, (q, m) in enumerate(sorted(precios), 1):
        elegido = seleccion(muestra, i)
        comprobar(elegido == (m, q), (i, q, m, elegido))
    print('All covered ranks checked at X =', muestra, 'ranks =', len(precios))


def calcular():
    for q in map(Q, ['4/3', '3/2', '27/16', '16/9', '4096/2187', '243/128']):
        print('q, activation mass, terminal mass:', q, atomo(q), q*atomo(q)/2)
    masas, resto = parcial(90)
    for nombre, cifra, margen in [
            ('lambda', sum(masas.values()), resto),
            ('P', sum(q*p/2 for q, p in masas.items()), resto),
            ('f(2)', sum((2-q)*p for q, p in masas.items())/24, resto/24)]:
        print(nombre, 'outward endpoints in 1e-30 units:', intervalo(cifra, margen, 30))
    for x in (10**4, 10**6, 10**9, 10**15, 10**40):
        puesto = (terminales(x)+1)//2
        print('X, lower rank, selection:', x, puesto, seleccion(x, puesto))


if __name__ == '__main__':
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument('--ceiling', type=int, required=True)
    args = opciones.parse_args()
    if args.ceiling < 2:
        opciones.error('ceiling must be at least two')
    calcular()
    verificar(args.ceiling)
