"""Construcciones finitas con bits sesgados. La prueba de existencia es escrita."""
import argparse
import random
from math import isqrt

from control_potencias import paso


def avanzar(filas, bit):
    for i, (a, q, pendiente) in enumerate(filas):
        valor = a+pendiente*bit
        if valor % 2:
            filas[i] = ((3*valor+1)//2, q+1, 3*pendiente)
        else:
            filas[i] = (valor//2, q, pendiente)


def amplitud(filas):
    pesos = [q for _, q, _ in filas]
    return max(pesos)-min(pesos)


def techo_raiz(x):
    return 1+isqrt(x-1)


def ensayar(filas, g, longitud, generador):
    """El par elegido ocupa las posiciones 0 y 1, en orden de peso."""
    actuales = filas.copy()
    cerrado = g == 0
    palabra = sesgos = 0
    for j in range(longitud):
        a, b = actuales[0][0], actuales[1][0]
        if not cerrado and (a-b) % 2:
            bit = (a % 2) ^ (generador.randrange(20) < 11)
            sesgos += 1
        else:
            bit = generador.randrange(2)
        avanzar(actuales, bit)
        palabra += bit << j
        if actuales[0][1] == actuales[1][1]:
            cerrado = True
    m = len(filas)
    u = techo_raiz(2*m*longitud)
    if actuales[0] != actuales[1] or sesgos > 10*(g+2*u):
        return None
    for (_, q, _), (_, p, _) in zip(filas, actuales):
        if abs(20*(p-q)-10*longitud) > sesgos+20*u:
            return None
    assert amplitud(actuales) <= amplitud(filas)+g+4*u
    return actuales[1:], palabra, 4*u


def reunir(d, r, generador, intentos):
    n = d+2
    t = 1
    while t**3 < n**4:
        t += 1
    l = t+3
    v = r+8*generador.getrandbits(t)
    filas = [(a, p, 3**p) for a in (1, 2) for p in range(d+1)]
    for j in range(l):
        avanzar(filas, (v >> j) & 1)
    filas = sorted(set(filas))
    m0, a0 = len(filas), amplitud(filas)
    suma = f = 0
    while len(filas) > 1:
        m = len(filas)
        filas.sort(key=lambda fila: fila[1])
        g, i = min((filas[i+1][1]-filas[i][1], i) for i in range(m-1))
        assert (m-1)*g <= amplitud(filas)
        filas = filas[i:i+2]+filas[:i]+filas[i+2:]
        longitud = 24*(g+(n-1).bit_length())
        for _ in range(intentos):
            resultado = ensayar(filas, g, longitud, generador)
            if resultado:
                break
        else:
            raise AssertionError((d, r, l, m, g))
        filas, palabra, e = resultado
        v += palabra << l
        l += longitud
        f = max(f, e-g//m)
        suma += g
        for a, q, pendiente in filas:
            assert pendiente == 3**q
            assert 0 <= (a << l)-pendiente*v <= (1000*n)**2 << l
    assert suma <= max(0, 2*m0-3)*a0+2*m0*m0*f
    assert v % 8 == r and v < 1 << l
    final, peso, pendiente = filas[0]
    for copia in (0, 1):
        w = v+(copia << l)
        for p in range(d+1):
            for a in (1, 2):
                x, s = paso(a+3**p*w, l)
                assert (x, s+p) == (final+pendiente*copia, peso)
    return l, m0, suma


def principal():
    lector = argparse.ArgumentParser(description=__doc__)
    lector.add_argument('--anchos', type=int, nargs='+', required=True)
    lector.add_argument('--semilla', type=int, required=True)
    lector.add_argument('--intentos', type=int, required=True)
    opciones = lector.parse_args()
    generador = random.Random(opciones.semilla)
    print(f'Semilla {opciones.semilla}, hasta {opciones.intentos} intentos por par.')
    for d in opciones.anchos:
        assert d >= 0
        resultados = [reunir(d, r, generador, opciones.intentos) for r in range(8)]
        longitudes, etiquetas, costes = zip(*resultados)
        print(f'D={d} pasos por r={longitudes} máximo m={max(etiquetas)} máxima suma g={max(costes)}')


if __name__ == '__main__':
    principal()
