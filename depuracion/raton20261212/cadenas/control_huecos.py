"""Cotejo entero del producto para retardos dispares y de las fusiones."""
from argparse import ArgumentParser
from collections import Counter
from itertools import groupby
from math import prod

from control_dobles import orbita, construir


def orden_dos(z):
    assert z
    return (abs(z) & -abs(z)).bit_length()-1


def divisor(z):
    dos = 2**orden_dos(z)
    valor = abs(z)//dos
    tres = 1
    while valor % 3 == 0:
        tres *= 3
        valor //= 3
    return dos, tres


def tramos(palabra):
    inicio = 0
    partes = []
    for h, grupo in groupby(palabra):
        fin = inicio+len(list(grupo))
        if h:
            partes.append((inicio, fin, h))
        inicio = fin
    return partes


def limpiar(valores, partes):
    salida = []
    for a, b, h in partes:
        assert 0 <= a < b and h > 0
        e = a+orden_dos(valores[a+h]-valores[a])
        assert b <= e
        assert all((valores[t+h]-valores[t]) % 2 == 0 for t in range(a, e))
        assert (valores[e+h]-valores[e]) % 2
        salida.append((a, b, h, e))
    return salida


def fusionar(lista, salto, cuenta):
    pila = []
    for actual in lista:
        while pila and pila[-1][2]+pila[-1][3]+salto > actual[2]+actual[3]:
            a, b, h, e = pila.pop()
            _, fin, _, _ = actual
            nuevo = min(e, fin)
            assert b <= nuevo <= fin and fin-nuevo <= salto+h
            cuenta['fusiones'] += 1
            cuenta['fusiones_con_perdida'] += int(nuevo < fin)
            cuenta['fusiones_con_extension'] += int(nuevo > b)
            actual = (a, nuevo, h, e)
        pila.append(actual)
    return pila


def medir(x, etiquetas, ancho, salto, cuenta):
    n = len(etiquetas)
    b_inicial = x.bit_length()
    valores, p = orbita(x, 4*(n+ancho+b_inicial))
    original = limpiar(valores, tramos(etiquetas))
    final = fusionar(original, salto, cuenta)
    m = len(final)
    assert final == limpiar(valores, [(a, b, h) for a, b, h, _ in final])
    anteriores = {t for a, b, _, _ in original for t in range(a, b)}
    actuales = {t for a, b, _, _ in final for t in range(a, b)}
    assert len(anteriores-actuales) <= (salto+ancho)*(len(original)-m)
    factores = [3**(p[a+h]-p[a])-2**h for a, _, h, _ in final]
    comun = prod(factores)
    assert comun % 2 and abs(comun) <= 3**(m*ancho)
    previo = u = anterior = orden = omitidos = 0
    reales = finitos = 1
    limite = 3**((m+1)*ancho)
    for (a, b, h, e), factor in zip(final, factores):
        d = a-previo
        q = p[a]-p[previo]
        omitidos += q
        assert d >= q >= 0
        resto = 2**d*valores[a]-3**q*valores[previo]
        assert 0 <= resto <= 2**(d-q)*3**q
        cociente = comun//factor

        def coordenada(t):
            assert 3**(p[t+h]-p[t])-2**h == factor
            r = cociente*2**h*(valores[t+h]-valores[t])
            v = r-comun*valores[t]
            assert abs(v) <= limite
            return 2**t*3**(n-p[t])*r, v

        z, v = coordenada(a)
        fin, siguiente = coordenada(b)
        assert z == fin
        dos, tres = divisor(z)
        assert dos == 2**(e+h) and tres >= 3**(n-p[a])
        assert not anterior or orden+salto <= e+h
        if anterior:
            forma = comun*resto+2**d*v-3**q*u
            assert abs(forma) <= 3*limite*2**(d-q)*3**q
            assert z-anterior == 2**previo*3**(n-p[a])*forma
        assert z != anterior
        assert abs(z) <= 2**(b_inicial+4*n+2*(m+1)*ancho+1)
        reales *= abs(z-anterior)
        finitos *= dos*tres
        cuenta['negativas'] += int(z < 0)
        cuenta['filas'] += 1
        anterior, previo, u, orden = z, b, siguiente, e+h
    assert omitidos <= sum(valores[t] % 2 for t in range(n) if t not in actuales)
    assert reales*2**(len(actuales)+omitidos) <= (
        finitos*(3*limite)**m*2**b_inicial*3**omitidos)
    cuenta['productos'] += 1
    cuenta['sin_tramos'] += int(m == 0)
    cuenta['retardos_distintos'] += int(len({v[2] for v in final}) > 1)
    cuenta['max_dimension'] = max(cuenta['max_dimension'], m)


def ejecutar(tope, n, ancho):
    if not __debug__ or not (tope >= 8 and n >= 16 and 3 <= ancho <= n):
        raise ValueError('Usar controles activos, tope >= 8, pasos >= 16 y 3 <= ancho <= pasos')
    cuenta = Counter()
    for x in range(1, tope+1):
        valores = orbita(x, n+ancho)[0]
        posibles = [[h for h in range(1, ancho+1)
                    if valores[t] != valores[t+h] and (valores[t]-valores[t+h]) % 2 == 0]
                    for t in range(n)]
        filas = [[h if h in lista else 0 for lista in posibles] for h in range(1, ancho+1)]
        filas += [[lista[(m*t+x) % len(lista)] if lista else 0
                   for t, lista in enumerate(posibles)] for m in [1, 3]]
        for etiquetas in filas:
            for salto in [1, 3, 8]:
                medir(x, etiquetas, ancho, salto, cuenta)
    # Todos los ciclos de palabra de hasta ancho bits. El bit final
    # contrario fuerza el desacuerdo incluso para el patrón 10.
    for h in range(1, ancho+1):
        for patron in range(2**h):
            palabra = [(patron >> (i % h)) & 1 for i in range(n+h)]
            palabra.append(1-palabra[n])
            x = construir(palabra)[0][0]
            etiquetas = [h if i % 5 else 0 for i in range(n)]
            medir(x, etiquetas, ancho, 2, cuenta)
            cuenta['palabras'] += 1
    print('Orígenes 1 a', tope, 'pasos', n, 'retardos 1 a', ancho)
    for clave, valor in sorted(cuenta.items()):
        print(clave, valor)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--tope', type=int, required=True)
    parser.add_argument('--pasos', type=int, required=True)
    parser.add_argument('--ancho', type=int, required=True)
    opciones = parser.parse_args()
    ejecutar(opciones.tope, opciones.pasos, opciones.ancho)
