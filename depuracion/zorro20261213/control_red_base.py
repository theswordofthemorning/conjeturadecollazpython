"""Contraste físico para el padre de 212383. No usa la tabla ternaria de C++."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path

from control_identidad_base import CENTRO, PASO, atajo


BORDE = 756994904050345
TESTIGO = 85838097159831338724
PLAZO = 59


def x(t):
    return CENTRO+PASO*t


def invierte(y, h):
    """Todas las entradas físicas desde unidades. Sin límite de peso."""
    entradas = []
    cuenta = [0]*(h+1)

    def retroceder(z, j):
        cuenta[j] += 1
        if z % PASO == CENTRO:
            entradas.append((j, z//PASO))
        if j < h:
            retroceder(2*z, j+1)
            if z % 9 in (2, 8):
                retroceder((2*z-1)//3, j+1)

    retroceder(y, 0)
    return sorted(entradas), cuenta


def paso_medio(a):
    """Construir T^a(X(i+2^a b))=Y+S*b por mitades."""
    filas = [(0, CENTRO, PASO)]
    for j in range(a):
        otras = []
        for i, z, s in filas:
            for b in (0, 1):
                y = z+b*s
                otras.append((i+b*(1 << j), atajo(y), (3 if y % 2 else 1)*s))
        filas = otras
    tabla = {}
    for i, y, s in filas:
        tabla.setdefault(y % PASO, []).append((i, y, s))
    return tabla


def entradas(y, h, a, tabla):
    """Para todos los relojes hasta h. La frontera se cruza una sola vez."""
    if y % 3 == 0 or y <= 0:
        raise ValueError(y)
    sitios = [y]
    for j in range(max(h-a, min(h, a-1))+1):
        for z in sitios:
            if j < a and z % PASO == CENTRO:
                yield j, z//PASO
            if j+a <= h:
                for i, w, s in tabla.get(z % PASO, ()):
                    if z >= w and (z-w) % s == 0:
                        yield j+a, i+((z-w)//s << a)
        sitios = ([2*z for z in sitios] +
                  [(2*z-1)//3 for z in sitios if z % 9 in (2, 8)])


def verifica(y, pareja):
    h, t = pareja
    z = x(t)
    w = 0
    for _ in range(h):
        w += z % 2
        z = atajo(z)
    assert z == y
    return w


def camino(z, h):
    sitios = [z]
    for _ in range(h):
        sitios.append(atajo(sitios[-1]))
    return sitios


def toca_uno(t):
    z = x(t)
    sitios = [z]
    for _ in range(1000):
        if z == 1:
            return sitios
        z = atajo(z)
        sitios.append(z)
    raise ValueError(t)


def reunir(a, b):
    izq = toca_uno(a)
    der = toca_uno(b)
    inter = set(der)
    z = next(y for y in izq if y in inter)
    return izq[:izq.index(z)+1], der[:der.index(z)+1]


def cubrir(rama, t, a, tabla):
    fin = len(rama)-1
    i = min(fin, PLAZO)
    arcos = []
    j = i
    while i < fin:
        h, u = min(entradas(rama[i], PLAZO-1, a, tabla))
        verifica(rama[i], (h, u))
        arcos.append((t, j, u, h, rama[i]))
        avance = min(PLAZO-h, fin-i)
        assert avance > 0
        i += avance
        j = h+avance
        t = u
    return arcos, t, j


def cadena(t, u, a, tabla):
    izq, der = reunir(t, u)
    unos, l, i = cubrir(izq, t, a, tabla)
    otros, r, j = cubrir(der, u, a, tabla)
    assert izq[-1] == der[-1]
    arcos = (unos+[(l, i, r, j, izq[-1])]+
             [(z, b, w, d, y) for w, d, z, b, y in reversed(otros)])
    for v, k, z, q, y in arcos:
        assert v == t and 0 <= k <= PLAZO and 0 <= q <= PLAZO
        verifica(y, (k, v))
        verifica(y, (q, z))
        t = z
    assert t == u
    print('Longitudes de los dos brazos, sitio común, enlaces, máximo reloj',
          len(izq)-1, len(der)-1, izq[-1], len(arcos),
          max(max(i, j) for v, i, w, j, y in arcos))
    return arcos


def medir(a, salida):
    directas, cuenta = invierte(BORDE, 58)
    assert directas[0] == (58, TESTIGO)
    print('Visitas al borde', BORDE, directas)
    print('Nodos hasta 57 y en 58', sum(cuenta[:58]), cuenta[58])
    tabla = paso_medio(a)
    print('Partición en el paso', a, 'restos distintos', len(tabla))
    assert sorted(entradas(BORDE, 58, a, tabla)) == directas
    print('Pesos', [verifica(BORDE, par) for par in directas])
    assert BORDE not in toca_uno(0)
    assert toca_uno(TESTIGO)[58] == BORDE
    assert toca_uno(TESTIGO).index(1) == 58+373
    print('Máximo de X(0) hasta el 1', max(toca_uno(0)))
    arcos = cadena(TESTIGO, 0, a, tabla)
    if salida:
        salida.write_text(''.join(' '.join(map(str, v))+'\n' for v in arcos))
    for destino in (1, 2, 4, 5, 7, 8, 212383, CENTRO, 1594324, 21545168996428):
        opciones = sorted(entradas(destino, 58, a, tabla))
        pesos = Counter(verifica(destino, par) for par in opciones)
        assert min(pesos) <= 16
        print('Destino', destino, 'primera', opciones[0], 'cantidad', len(opciones),
              'peso mínimo', min(pesos))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--particion', type=int, required=True, choices=range(14, 21))
    parser.add_argument('--salida', type=Path)
    args = parser.parse_args()
    medir(args.particion, args.salida)
