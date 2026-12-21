"""Codex B. Cotas racionales para cualquier ventana de precisiones ternarias, F4-314."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from fractions import Fraction as F
from pathlib import Path


def leer(ruta):
    with ruta.open() as f:
        for fila in DictReader(f):
            yield {k: int(v) for k, v in fila.items()}


def precio(x, j, z, w):
    y, p = x, 0
    for _ in range(j):
        p += y % 2
        y = (3*y+1 if y % 2 else y)//2
    assert y == z > 2 and p == w and 3**w > 2**j
    return F((z+1) << j, 3**w)


def separacion(m):
    # A ambos lados de 3^r basta la potencia de dos más cercana.
    v, k = F(1), 1
    for r in range(1, m+1):
        p = 3**r
        while 2*k < p:
            k *= 2
        assert k < p < 2*k and k == 1 << (p.bit_length()-1)
        v = min(v, F(p-k, p), F(2*k-p, p))
    return v


def logaritmo(x):
    t = F(x-1, x+1)
    n = 120
    a = 2*sum(t**(2*i+1)/(2*i+1) for i in range(n))
    return a, a+2*t**(2*n+1)/(1-t*t)


def vecinas(a, b, c, d, eta):
    # Separación para todos los 1 <= r <= b+d-1.
    e, f = logaritmo(2)
    g, h = logaritmo(3)
    assert b*c-a*d == 1
    assert 0 < 2*eta < min(b*g/f-a, c-d*h/e, 1)
    return b+d-1


def suma(z, a, m, eta, longitud):
    # Si 4*(2/3)^h <= (z+1)*eta, este h y los siguientes son buenos.
    p, q = eta.numerator, eta.denominator
    h = 0
    while (4*q << h) > (z+1)*p*3**h:
        h += 1
    grandes = 0 if h == 0 else 8*(z+1)*3**(h-1)
    assert grandes <= 512/((z+1)**2*eta**3)
    t = 1+F(longitud-1, m+1)+4/eta+grandes
    return 2*a*t/longitud, h


def ejemplo(x, j, z, w, m, n):
    a = precio(x, j, z, w)
    e = separacion(m)
    s, h = suma(z, a, m, e, n)
    assert s < F(1, 2) <= suma(z, a, m, e, n-1)[0]
    print('x', x, 'j', j, 'L', m, 'H', h, 'N', n)
    print('eta', e)
    print('Promedio inferior a', (s*10**12).__floor__()+1, 'sobre 10^12')


def calcular(base):
    datos = list(leer(base/'118.csv'))
    assert len(datos) == len({r['padre'] for r in datos}) == 6800
    assert datos[0] == dict(padre=27, primer_t=0, representante=27, destino16=233, peso16=12)
    ejemplo(27, 16, 233, 12, 305, 84663593)
    cimas = [t for t in leer(base/'cimas/minimos.csv') if t['hasta'] == 4616]
    assert len(cimas) == 1
    assert [cimas[0][p] for p in ['x', 'j', 'Z', 'w']] == [27, 45, 4616, 33]
    ejemplo(27, 45, 4616, 33, 664, 554775)
    e = F(7302291, 10**18)
    m = vecinas(93328606422, 58883794651, 10439860591, 6586818670, e)
    n = 10**33
    print('Simultáneo L', m, 'eta', e, 'N', n)
    total, costes, correccion = F(0), F(0), 0
    cortes = Counter()
    for v in datos:
        z, w, x = v['destino16'], v['peso16'], v['representante']
        assert x == v['padre']+589824*v['primer_t']
        a = precio(x, 16, z, w)
        s, h = suma(z, a, m, e, n)
        cortes[h] += 1
        total += s
        costes += a
        if h:
            # Recuento directo de la última altura mala mediante desigualdad entera.
            r = max(i for i in range(128) if (4*e.denominator << i) > (z+1)*e.numerator*3**i)
            assert r+1 == h < 128
            correccion += 16*(z+1)**2*3**r*3**(16-w)
    assert costes == F(37682268701261824, 14348907)
    assert total*n == 2*costes*(1+4/e+F(n-1, m+1))+F(correccion*65536, 3**16)
    assert total < F(157, 1000)
    print('Suma de costes', costes)
    print('Valores de H y recuentos', sorted(cortes.items()))
    print('Promedio total', total)
    print('Promedio inferior a', (total*10**12).__floor__()+1, 'sobre 10^12')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--evidencia', type=Path, required=True)
    if not __debug__:
        p.error('Se requieren aserciones activas')
    calcular(p.parse_args().evidencia)
