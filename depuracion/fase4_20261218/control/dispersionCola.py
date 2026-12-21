"""Controles enteros de ventanas, paridades y dos usos de la misma columna."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from intervaloVisita import salto
from inicioDesdeCero import escribir


def palabra(v, n):
    pares = []
    for i in range(n):
        if v % 2:
            v = (3*v+1)//2
        else:
            pares.append(i)
            v //= 2
    return tuple(pares)


@cache
def tabla(n, h):
    m = 1 << n
    # Para cada posición par i y su rango j, empezando en 0,
    # sumar la corrección de precio con signo menos.
    base = [-(pow(3, -i, m) << i) % m for i in range(n)]
    return [[(3**j*r) % m for r in base] for j in range(h)]


def generar(n, h):
    m = 1 << n
    p = tabla(n, h)
    for resto in combinations(range(2, n), h-1):
        ceros = (0, *resto)
        yield sum(p[j][i] for j, i in enumerate(ceros)) % m, ceros


def residuos(n, h):
    a = dict(generar(n, h))
    assert len(a) == comb(n-2, h-1)
    directo = {}
    for v in range(2, 1 << n, 4):
        l = palabra(v, n)
        if len(l) == h:
            directo[v+1] = l
    assert a == directo
    return sorted(a)


def corta(a, m, b):
    return [min((u*z+b) % m for u in a) for z in range(m)]


def energia(n, a, b):
    m = 1 << n
    l = len(a)
    filas = []
    primeros = corta(a, m, b)
    for s in range(1, n+1):
        d = m >> s
        mal = sum(2*d <= v for v in primeros)
        assert mal*l <= 3*m*4**s
        g = d
        total = 0
        cruces = 0
        while g < m:
            acumulada = completa = 0
            for z in range(m):
                sitios = [u*z % (2*g) for u in a]
                for c in range(g):
                    x = sum((u+c) % (2*g) < d for u in sitios)
                    y = sum((u+c) % g < d for u in sitios)
                    pulso = 2*x-y
                    completa += pulso**2
                    if (c-b+d) % g < d:
                        # Sumar realmente el cuadrado en el intervalo trasladado.
                        t = b+m-d+(c-b+d) % g
                        alto = sum((u+t) % (2*g) < d for u in sitios)
                        acumulada += (2*g*alto-d*l)**2
            iguales = sum(c*c for c in Counter(u % (2*g) for u in a).values())
            assert completa == d*m*iguales
            assert completa <= l*m*m*d//(2*g)
            assert 2*acumulada <= 3*total+6*g*g*completa
            assert acumulada <= 3*l*d*m*m*2*g
            total = acumulada
            cruces += completa
            g *= 2
        assert mal*d*(d*l)**2 <= total
        filas.append((n, l, b, d, mal, cruces, total))
    return filas


def medias(n, h, b):
    a = residuos(n, h)
    m = 1 << n
    l = len(a)
    s = (l.bit_length()-1)//2
    assert 4**s <= l < 4**(s+1)
    v = corta(a, m, b)
    suma = sum(v)+m
    assert suma <= 25*m*(m >> s)
    for i in range(n+1):
        t = m >> i
        e = sum(max(0, q+1-t) for q in v)
        assert e*l <= 24*m*m*((1 << i)-1)
    z = 1
    vistos = set()
    for _ in range(m//4):
        assert z not in vistos and z % 8 in (1, 3)
        vistos.add(z)
        z = 3*z % m
    assert z == 1 and len(vistos) == m//4
    impares = [v[z]+1 for z in vistos]
    return (n, h, b, l, s, suma, sum(impares), min(impares), max(impares))


def padre(r, K, n):
    z, w = salto(r, 16)
    c = 3**(w+2)
    h = n//5
    m = 1 << n
    l = 4961*(16+K)//7863+2-w
    k = l+h-n
    assert n == 5*h and k >= 4*n and k+n <= K and z+1 <= 1 << k
    # Mínimo en la progresión positiva v0+c*i.
    v0 = (pow(2, -k, c)*(z+1)-1) % c+1
    inv = pow(c, -1, m)
    u0 = pow(3, -k, m)
    i, u, pares = min((((u*u0-v0)*inv) % m, u, p) for u, p in generar(n, h))
    a = v0+c*i
    t, resto = divmod((a << k)-z-1, c)
    assert not resto and 0 <= t < (i+1) << k and (3**k*a) % m == u
    assert palabra(3**k*a-1, n) == pares
    # Segunda vía. Despejar t directamente en módulo 2^(k+n).
    modulo = m << k
    inversa = pow(c, -1, modulo)
    otro = min((inversa*((v*u0 << k)-z-1)) % modulo for v, _ in generar(n, h))
    assert t == otro
    x = r+589824*t
    y, j = salto(x, 16)
    assert j == w and y == z+c*t
    pendiente = False
    for d in range(16, 16+K):
        assert 7863*j > 4961*d and y % 3
        pendiente |= 7863*(j-1) <= 4961*d
        if y % 3 == 1:
            assert y % 2 or not pendiente
            pendiente = False
        j += y % 2
        y = (3*y+1 if y % 2 else y)//2
        if d+1 == 16+k+n:
            assert j == w+l and not pendiente
    assert 7863*j > 4961*(16+K)
    return (r, K, n, h, l, k, i, a, t, l-t.bit_length())


def cimas(fechas):
    n, h = 192, 4
    m = 1 << n
    candidatos = [(m, (), 0)]*len(fechas)
    # s=J-1, k+n=s+11, k+n-h=s+7.
    ks = [j-1+11-n for j in fechas]
    assert min(ks) >= 8
    vs = [pow(3, -k, m) for k in ks]
    cuenta = 0
    for u, pares in generar(n, h):
        cuenta += 1
        for i, b in enumerate(vs):
            a = u*b % m
            if a < candidatos[i][0]:
                candidatos[i] = (a, pares, u)
    assert cuenta == comb(190, 3)
    resultados = []
    for j, k, (a, pares, u) in zip(fechas, ks, candidatos):
        x = (a << k)-1
        assert 1 < x and u == (3**k*a) % m and u % 4 == 3
        assert palabra(x, k+n) == tuple(k+i for i in pares)
        y, w = salto(x, k+n)
        assert w == j+6 and y > 2
        assert (y+1) << (j-1) > 3**(j-1)*(x+1)
        assert 3**w*(x+1) <= (y+1) << (k+n) < 3**w*(x+2)
        assert (y+1) << n <= 3**(n-h)*(3**k*a-1+2**h)
        resultados.append((j, k, *pares, cuenta, a, x, j-x.bit_length()))
    return resultados


def control(op):
    assert 48**48 > 128*47**47 and 5**25 > 2**58
    assert 3**7 > 2**11
    energia_total = []
    for n in range(4, op.energia+1):
        a = residuos(n, max(2, n//3))
        energia_total.extend(energia(n, a, 0))
        energia_total.extend(energia(n, list(range(0, 2**n, 1 << (n//2))), (1 << n)-3))
    escribir(op.salida/'pulsos.csv', 'n cantidad b d malas energia total', energia_total)
    promedios = []
    for n in op.medias:
        for b in (0, 3, (1 << n)-1):
            promedios.append(medias(n, max(2, n//5), b))
    escribir(op.salida/'medias.csv', 'n h b cantidad s suma restringida menor mayor', promedios)
    print('Pulsos y medias', len(energia_total), len(promedios), flush=True)
    altas = cimas(op.fechas)
    escribir(op.salida/'alturas.csv', 'j k p0 p1 p2 p3 cuenta a x ahorro', altas)
    print('Fechas y ahorro de la cota en bits', [(t[0], t[-1]) for t in altas], flush=True)
    testigos = [padre(r, k, n) for r in op.padres for k in op.cortes for n in op.longitudes]
    escribir(op.salida/'testigos.csv', 'r K n h l k i a t ahorro', testigos)
    print('Por padre', len(testigos), 'ahorros', min(p[-1] for p in testigos),
          max(p[-1] for p in testigos), flush=True)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--energia', type=int, required=True)
    for c in ('medias', 'fechas', 'padres', 'cortes', 'longitudes'):
        p.add_argument('--'+c, nargs='+', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    control(p.parse_args())
