"""Contraste por órbitas directas para un corte binario y para sus clases ternarias."""

import argparse

from visitas_una_division import cruces


def paso(x):
    return (3*x+1)//2 if x % 2 else x//2


def cotejar_clases(impares, potencia):
    modulo = 3**impares
    max_largo = modulo.bit_length()-1
    esperados = {f: set() for f in range(1, potencia+1)}
    for largo in range(1, max_largo+1):
        for origen in range(2**largo):
            x, s = origen, 0
            for _ in range(largo):
                s += x % 2
                x = paso(x)
            if s > impares:
                continue
            for f, clases in esperados.items():
                if 3**s > 2**(largo+f):
                    clases.update(range(x % 3**s, modulo, 3**s))
    for f, esperado in esperados.items():
        calculado = set()
        for resto in (1, 2):
            for s, clases in enumerate(cruces(f, impares, resto)):
                for x in clases:
                    calculado.update(range(x, modulo, 3**s))
        assert calculado == esperado, (f, len(calculado), len(esperado))
    print('Palabras directas e inversas coinciden para', potencia,
          'umbrales en módulo', modulo)


def cotejar_orbitas(maximo):
    menor_coste = {}
    primero = None
    total = ganancias = sitios = 0
    for m in range(1, maximo+1):
        t = ((m+1) & -(m+1)).bit_length()-1
        cima = 3**t*((m+1) >> t)-1
        if t >= 2 and cima % 4 == 2:
            v, unidad = 0, m
            while unidad % 3 == 0:
                unidad //= 3
                v += 1
            x = m
            anterior = x in menor_coste
            for _ in range(t):
                x = paso(x)
                anterior |= x in menor_coste
            n = paso(x)
            assert (n in menor_coste) == anterior
            x, h = n, 0
            while x % 2:
                x = paso(x)
                h += 1
                sitios += 1
                if x in menor_coste:
                    assert menor_coste[x] >= v+t+h+1
                if h == 1:
                    assert (4*x == 3**(t+1)*((m+1) >> t)-1)
                    assert (x in menor_coste) == (anterior or 4*x in menor_coste)
                    if m % 3 == 0:
                        total += 1
                        if not anterior and x in menor_coste:
                            ganancias += 1
                            if primero is None:
                                primero = (m, x, menor_coste[x])
        x, s = m, 0
        while True:
            previo = menor_coste.get(x)
            if previo is not None and previo <= s:
                break
            menor_coste[x] = s
            s += x % 2
            x = paso(x)
    print('Candidatos múltiples de tres', total, 'primeras visitas nuevas', ganancias)
    print('Sitios de segunda subida contrastados, todas las clases ternarias', sitios)
    print('Primer ejemplo (m, sitio, mínimo de impares)', primero)


if __name__ == '__main__':
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument('--impares', type=int, required=True)
    opciones.add_argument('--potencia', type=int, required=True)
    opciones.add_argument('--maximo', type=int, required=True)
    args = opciones.parse_args()
    if min(args.impares, args.potencia, args.maximo) < 1:
        opciones.error('Los tres límites deben ser positivos.')
    cotejar_clases(args.impares, args.potencia)
    cotejar_orbitas(args.maximo)
