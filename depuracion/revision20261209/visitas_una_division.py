"""Acota las primeras visitas tras una división y un impar, en múltiplos de tres."""

import argparse
from collections import Counter
from fractions import Fraction

from masa_rampa_impar import destino


def cruces(exponente, presupuesto, resto):
    """Cilindros del primer prefijo inverso con ganancia mayor que 2^exponente."""
    modulo = 3**presupuesto
    tres = [3**s for s in range(presupuesto+1)]
    inversas = [pow(2, -j, modulo) for j in range(modulo.bit_length()+1)]
    encontrados = [set() for _ in tres]
    pila = [(0, 0, 0)]
    while pila:
        largo, s, residuo = pila.pop()
        if tres[s] > 2**(exponente+largo):
            encontrados[s].add(residuo % tres[s])
            continue
        if 2**(exponente+largo+presupuesto-s) >= modulo:
            continue
        pila.append((largo+1, s, residuo))
        if s < presupuesto:
            siguiente = (residuo+tres[s]*inversas[largo+1]) % modulo
            if s or siguiente % 3 == resto:
                pila.append((largo+1, s+1, siguiente))
    return encontrados


def cola(exponente, presupuesto, reloj, resto):
    """Masa de cruces omitidos, primero por multiplicidad y al final por peso inclinado."""
    vivos = Counter({(0, 0): 1})
    masa = Fraction()
    tres = [3**s for s in range(reloj+1)]
    for j in range(1, reloj+1):
        nuevos = Counter()
        for (s, r), cantidad in vivos.items():
            nuevos[s, r] += cantidad
            proximo = r if s else pow(2, -j, 3)
            if proximo != resto:
                continue
            if tres[s+1] > 2**(exponente+j):
                if s+1 > presupuesto:
                    masa += Fraction(3*cantidad, tres[s+1])
            else:
                nuevos[s+1, proximo] += cantidad
        vivos = nuevos
    auxiliar = sum(c*tres[s] for (s, _), c in vivos.items())
    return masa + Fraction(3*auxiliar, 4**(exponente+reloj))


def censar(impares, potencia, reloj, maximo, altura):
    parametros = [[], []]
    omitido = [Fraction(), Fraction()]
    coef = [Fraction(0), Fraction(3, 5), Fraction(12, 5)]
    for z in range(1, maximo+1, 2):
        camino = (0, 0) if z == 1 else destino(z, altura)
        if camino is None:
            continue
        h, largo = camino
        for rama in (0, 1):
            if rama == 0 and z == 1:
                continue
            f = largo-h+rama
            resto = (pow(2, f, 3)-z) % 3
            if not resto:
                continue
            if h <= 2+rama and f <= potencia:
                parametros[rama].append((f, z, resto))
            else:
                omitido[rama] += coef[resto]/4**f

    tamano = 3**(impares-1)
    mascaras = [bytearray(tamano), bytearray(tamano)]
    for f, resto in sorted({(f,r) for grupo in parametros for f,_,r in grupo}):
        clases = cruces(f, impares, resto)
        error = cola(f, impares, reloj, resto)
        for rama, grupo in enumerate(parametros):
            for exponente, z, r in grupo:
                if (exponente,r) != (f,resto):
                    continue
                omitido[rama] += error
                k = 2**f
                for s, residuos in enumerate(clases):
                    if not residuos:
                        continue
                    periodo = 3**(s-1)
                    inversa = pow(k, -1, periodo)
                    marca = bytes([1])*(tamano//periodo)
                    for y in residuos:
                        assert (y-k+z)%3 == 0
                        v = ((y-k+z)//3*inversa) % periodo
                        mascaras[rama][v::periodo] = marca

    for rama in (0, 1):
        fuera = Fraction(9, 16*maximo) + Fraction(9,16)**(altura+1)
        omitido[rama] += Fraction(12,5)*fuera/4**rama
    antes, despues = (int.from_bytes(v, 'little') for v in mascaras)
    masa_antes = Fraction(antes.bit_count(), tamano)
    ganancia = Fraction((despues & ~antes).bit_count(), tamano)
    union = masa_antes + ganancia
    omitido[0] = min(omitido[0], Fraction(29721,10**6)-masa_antes)
    assert min(omitido) >= 0
    return (tamano, antes.bit_count(), despues.bit_count(), (antes & despues).bit_count(),
            (ganancia-omitido[0], ganancia+omitido[1]),
            (1-union-sum(omitido), 1-union), omitido)


def exterior(intervalo):
    a, b = intervalo
    return ((a*10**6).__floor__(), (b*10**6).__ceil__())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for nombre in ('impares','potencia','reloj','maximo','altura'):
        parser.add_argument('--'+nombre, required=True, type=int)
    a = parser.parse_args()
    if min(a.impares,a.potencia,a.maximo,a.altura) < 1 or 2**a.reloj < 3**a.impares:
        parser.error('Se requieren límites positivos y reloj suficiente para el censo.')
    modulo, antes, despues, ambas, nuevos, quedan, errores = censar(
        a.impares, a.potencia, a.reloj, a.maximo, a.altura)
    print('clases de m/3',modulo,'en A finito',antes,'en B finito',despues,'en ambos',ambas)
    print('primera visita al volver a subir, por millón',*exterior(nuevos))
    print('sobreviven hasta la nueva subida inclusive, por millón',*exterior(quedan))
    print('colas A y B, por millón ≤',*((e*10**6).__ceil__() for e in errores))
