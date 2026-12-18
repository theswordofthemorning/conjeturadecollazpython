"""Un único padre. Primeros impactos directos y clase de exponentes."""
from argparse import ArgumentParser
from time import perf_counter_ns

BASE = 212383
MODULO = 589824
CENTRO = 574085
PASO = 1594323
PERIODO = 1062882


def atajo(x):
    return (3*x+1)//2 if x % 2 else x//2


def exponente(y, inicio):
    """El 2 recorre las unidades. Levantar una cifra ternaria por etapa."""
    assert y % 3 and inicio % 3
    j = int(y % 3 != inicio % 3)
    for a in range(1, 13):
        posibles = [j+2*3**(a-1)*b for b in range(3)]
        d = 3**(a+1)
        aciertos = [i for i in posibles if (pow(2, i, d)*y-inicio) % d == 0]
        assert len(aciertos) == 1
        j = aciertos[0]
    return j


def orden():
    assert 3**13 == PASO and 2*3**12 == PERIODO
    assert pow(2, PERIODO, PASO) == 1
    assert all(pow(2, PERIODO//p, PASO) != 1 for p in (2, 3))
    k = exponente(BASE, CENTRO)
    assert k == 130837
    for u in (0, 1, 2, 17, 10**6):
        assert (pow(2, k+PERIODO*u, PASO)*BASE-CENTRO) % PASO == 0
    a = BASE
    for j in range(k):
        assert a != CENTRO
        a = 2*a % PASO
    assert a == CENTRO
    print('Exponente inicial y periodo', k, PERIODO)
    # Comprobar dos miembros completos sin imprimir sus miles de cifras.
    for u in (0, 1):
        t, resto = divmod(BASE << (k+PERIODO*u), PASO)
        assert resto == CENTRO
        y = BASE+MODULO*t
        for _ in range(16):
            y = atajo(y)
        assert y == BASE << (k+PERIODO*u)
        print('u, bits de t, reloj T', u, t.bit_length(), 16+k+PERIODO*u)


def impacto(t):
    y = BASE+MODULO*t
    for h in range(601):
        if y == 1 or y == BASE:
            return h, y
        y = atajo(y)
    raise ValueError(t)


def primero():
    limite = 88024
    largo = (0, 0)
    for t in range(1, limite):
        h, y = impacto(t)
        assert y == 1
        largo = max(largo, (h, t))
    assert impacto(limite) == (197, BASE)
    print('Primer t positivo con impacto, origen y reloj T',
          limite, BASE+MODULO*limite, 197)
    print('Mayor reloj a 1 con 0<t<88024 y t', *largo)


def pronto():
    # Excluir impactos antes del paso 16 por monotonía en cada posición.
    y = BASE
    z = BASE+MODULO
    for i in range(16):
        assert z > BASE and y % 2 == z % 2
        y, z = atajo(y), atajo(z)
    assert y == CENTRO and z-y == PASO
    sitios = [BASE]
    for j in range(45):
        encontrados = [x for x in sitios if x % PASO == CENTRO and x > CENTRO]
        if encontrados:
            assert j == 44 and len(encontrados) == 1
            t = encontrados[0]//PASO
            assert impacto(t) == (16+j, BASE)
            print('Primer reloj directo, t, origen, unidades a esa profundidad',
                  16+j, t, BASE+MODULO*t, len(sitios))
            return
        sitios = ([2*x for x in sitios] +
                  [(2*x-1)//3 for x in sitios if x % 9 in (2, 8)])
    raise AssertionError('Sin impacto')


def verificar(reloj):
    inicio = perf_counter_ns()
    orden()
    primero()
    pronto()
    assert impacto(143220) == (82, BASE)
    print('Otro impacto', 143220, BASE+MODULO*143220, 82)
    if reloj:
        print('Milisegundos', (perf_counter_ns()-inicio)/1e6)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--reloj', action='store_true')
    verificar(parser.parse_args().reloj)
