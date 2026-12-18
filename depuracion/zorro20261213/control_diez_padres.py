"""Piloto de diez padres. Búsqueda inversa y comprobación hacia delante.

Ejecutar con Python 3.10 o superior. No lanza cálculos al importar.
La tabla de tres sitios sólo aporta el orden inicial y el cruce ternario.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from time import perf_counter_ns


MODULO = 9 << 16
ANCHO = 1 << 14
TERNARIOS = 3**14
PILOTO = (212383, 68347, 142075, 355483, 429211,
          119899, 188443, 193627, 424603, 325567)


def leer(ruta):
    filas = []
    for linea in (ruta / 'padres_tres_20261215.txt').read_text().splitlines():
        r, k, a, b, c = map(int, linea.split())
        u = TERNARIOS-a-b-c
        assert 0 <= r < MODULO and 0 < k <= ANCHO and 0 < u <= TERNARIOS
        filas.append((k*u, r, k, u))
    assert len({r for _, r, _, _ in filas}) == len(filas) == 6800
    filas.sort()
    assert tuple(r for _, r, _, _ in filas[:10]) == PILOTO
    return filas


def atajo(z, h):
    peso = 0
    for _ in range(h):
        if z % 2:
            peso += 1
            z = (3*z+1)//2
        else:
            z //= 2
    return z, peso


def entrada(r):
    x, w = atajo(r, 16)
    if w != 11 or x % 3 != 2:
        return None
    q = (x+1)//3
    assert 27*q < 25*r and 27*3**12 < 25*MODULO
    return q


def buscar(y, e, limite, paso):
    """m=b+B*t, 0<b<limite, B<=paso. El objetivo es y+3^e*t."""
    if y < 1:
        return None
    pila = [(y, e, 0)]
    tope = paso.bit_length()-1
    while pila:
        b, v, j = pila.pop()
        if j+v > tope:
            continue
        pendiente = 3**v << j
        if pendiente <= paso and b < limite:
            return b, pendiente, j
        if v and b % 3:
            for d in range(1+(b % 3 == 1), tope-j-v+2, 2):
                pila.append((((b << d)-1)//3, v-1, j+d))
    return None


def sitios(x, e):
    assert x % 3 and e >= 1
    return ((x, e), (x//3, e-1), (3*x+x % 3, e+1))


def resolver(x, e, limite, paso):
    a, b, c = sitios(x, e)
    centro = buscar(*a, limite, paso)
    if centro:
        return centro, None, None
    return None, buscar(*b, limite, paso), buscar(*c, limite, paso)


def letra(t):
    x, i, d = t
    if x:
        return '.'
    return ('=' if d else '<') if i else ('>' if d else '-')


def comprobar(t, x, e, limite, paso):
    """No usa la inversión. Propaga simultáneamente el origen y el incremento."""
    for sitio, (y, v) in zip(t, sitios(x, e), strict=True):
        if sitio is None:
            continue
        b, pendiente, j = sitio
        assert 0 < b < limite and 0 < pendiente <= paso
        for _ in range(j):
            assert pendiente % 2 == 0
            if b & 1:
                b, pendiente = (3*b+1)//2, 3*pendiente//2
            else:
                b, pendiente = b//2, pendiente//2
        assert (b, pendiente) == (y, 3**v)


def caso_comun(i):
    # q=i+2^14*t positivo. En i=0 se arranca en q=2^14.
    q = i or ANCHO
    y, w = atajo(3*q-1, 14)
    return y, w+1, (27*q+24)//25, 27*ANCHO//25


def caso_propio(i, r, q):
    a = (i-q)*pow(3**12, -1, ANCHO) % ANCHO
    n = r+MODULO*a
    z = q+3**12*a
    assert z % ANCHO == i
    y, w = atajo(3*z-1, 14)
    assert (y, w+11) == atajo(n, 30)
    return y, w+13, n, MODULO*ANCHO


def tiempos(inicio, medio, fin):
    return f'{(medio-inicio)/1e6:.3f} {(fin-medio)/1e6:.3f}'


def huella(perfil):
    return sha256(''.join(perfil).encode()).hexdigest()[:16]


def porcentaje(fraccion):
    return f'{float(100*fraccion):.8f}'


def medir(ruta, reloj):
    filas = leer(ruta)
    adecuados = {r: entrada(r) for _, r, _, _ in filas}
    print('Admitidos en 10, 100 y 6800',
          *(sum(adecuados[r] is not None for _, r, _, _ in filas[:n])
            for n in (10, 100, 6800)))
    inicio = perf_counter_ns()
    comunes = [resolver(*caso_comun(i)) for i in range(ANCHO)]
    medio = perf_counter_ns()
    for i, t in enumerate(comunes):
        comprobar(t, *caso_comun(i))
    perfil = [letra(t) for t in comunes]
    fin = perf_counter_ns()
    c = Counter(perfil)
    print('Común', sorted(c.items()), huella(perfil))
    assert c == {'.': 14633, '=': 3, '<': 489, '>': 1, '-': 1258}
    if reloj:
        print('Milisegundos de búsqueda y revisión positiva', tiempos(inicio, medio, fin))
    propios = [i for i, e in enumerate(perfil) if e != '.']
    print('r q0 C = < > - diferencias huella pendientes/(2·6^14) %anterior %actual',
          'ms_busca ms_revisa' if reloj else '')
    grupos = Counter()
    for anteriores, r, k, u in filas[:10]:
        q = adecuados[r]
        inicio = perf_counter_ns()
        testigos = {i: resolver(*caso_propio(i, r, q)) for i in propios}
        medio = perf_counter_ns()
        resultado = perfil.copy()
        for i, t in testigos.items():
            comprobar(t, *caso_propio(i, r, q))
            resultado[i] = letra(t)
            assert (resultado[i] == '.' or perfil[i] == '-' or
                    resultado[i] in (perfil[i], '='))
        fin = perf_counter_ns()
        c = Counter(resultado)
        assert c['.'] == ANCHO-k
        cambios = sum(x != y for x, y in zip(resultado, perfil))
        quedan = (2*c['-']+c['<']+c['>'])*u
        assert 0 < quedan < 2*anteriores
        grupos[tuple(resultado)] += 1
        print(r, q, *(c[s] for s in '.=<>-'), cambios, huella(resultado), quedan,
              porcentaje(1-Fraction(anteriores, 6**14)),
              porcentaje(1-Fraction(quedan, 2*6**14)),
              tiempos(inicio, medio, fin) if reloj else '', flush=True)
    print('Multiplicidades exactas', sorted(grupos.values()))
    assert sorted(grupos.values()) == [1, 1, 8]


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--ruta', type=Path, default=Path(__file__).resolve().parent)
    parser.add_argument('--reloj', action='store_true')
    args = parser.parse_args()
    medir(args.ruta, args.reloj)
