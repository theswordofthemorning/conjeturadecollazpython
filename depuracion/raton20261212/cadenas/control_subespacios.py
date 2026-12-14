"""Cotejo entero de las tres valoraciones. Entradas 0,...,n-1 del atajo."""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations

from control_dobles import orbita


def elegir(x, y, n, d):
    tiempos = [0]
    for i in range(n):
        if i >= tiempos[-1]+d and (x[i]-y[i]) % 2:
            tiempos.append(i)
    if n >= tiempos[-1]+d:
        tiempos.append(n)
    return tiempos


def cotejar(fila, otra, n, d, cuenta):
    x, p = fila
    y, q = otra
    b = max(x[0], y[0]).bit_length()
    cambios = [t for t in range(n) if x[t] % 2 != y[t] % 2]
    r = len(cambios)
    tiempos = elegir(x, y, n, d)
    m = len(tiempos)-1
    assert 1 <= m <= r+1 and n-tiempos[-1] < d
    assert x[n] != y[n]
    z = [(x[t]-y[t]) * 3**(n-p[t]) << t for t in tiempos]
    assert max(map(abs, z)) <= 2**(5*n) or b > n
    pendientes = [3**(r+q[t]-p[t]) for t in tiempos]
    assert all(1 <= v <= 3**(2*r) for v in pendientes)
    coste = 8*3**(4*r)*(n+1)
    real = divisor = 1
    inicio = cargos = origenes = 0
    for i in range(1, m+1):
        u, t = tiempos[i-1:i+1]
        assert u+d <= t and (t == n or t in cambios)
        assert not any(u+d <= v < t for v in cambios)
        assert t < b+2*p[t]
        assert (x[t]-y[t]) << (t-u-d) == (x[u+d]-y[u+d])*3**(p[t]-p[u+d])
        dos = abs(z[i]) & -abs(z[i])
        assert dos >= 2**t and (t == n or dos == 2**t)
        resto = abs(z[i])
        assert resto
        tres = 1
        while resto % 3 == 0:
            resto //= 3
            tres *= 3
        assert tres >= 3**(n-p[u+d])
        anterior = pendientes[i-1]
        actual = pendientes[i]
        extra = cargo = 0
        if i == 1:
            forma = z[i]
            extra = b
            inicio = i
            cuenta['primera'] += 1
        elif actual == anterior:
            forma = z[i]-z[i-1]
            cuenta['misma'] += 1
        else:
            j = inicio-1
            cargo = p[u]-p[tiempos[j]]
            if not j:
                forma = z[i]
                extra = b
                cuenta['segunda'] += 1
            else:
                antigua = pendientes[j]
                assert anterior != antigua
                forma = ((anterior-antigua)*z[i] - (actual-antigua)*z[i-1]
                         + (actual-anterior)*z[j])
                cuenta['tres'] += 1
                cuenta['retorno'] += int(actual == antigua)
            inicio = i
        origenes += extra
        cargos += cargo
        impares = p[t]-p[u]
        pares = t-u-impares
        cota_real = coste*2**(u+pares+extra)*3**(n-p[u]+cargo)
        assert abs(forma)*2**cargo <= cota_real
        assert abs(forma)*2**(cargo+impares) <= coste*2**extra*3**(d+cargo)*dos*tres
        real *= abs(forma)
        divisor *= dos*tres
        cuenta['nula'] += int(forma == 0)
        cuenta['filas'] += 1
    peso = p[tiempos[-1]]
    assert cargos <= p[tiempos[-2]] and origenes <= 2*b
    assert real*4**peso <= divisor*(coste*3**d)**m * 2**(2*b)*3**peso
    cuenta['muestras'] += 1
    cuenta['corta'] += int(m == 1)
    cuenta['omite_final'] += int(tiempos[-1] != n)
    cuenta['sin_cambios'] += int(not r)
    cuenta['inicio_distinto'] += int(0 in cambios)
    cuenta['largas'] += int(16*b <= n)


def ejecutar(bits, pasos):
    if not __debug__ or bits < 4 or pasos < 16*bits:
        raise ValueError('Usar comprobaciones activas, bits >= 4 y pasos >= 16*bits')
    filas = [orbita(x, pasos) for x in range(1, 2**bits)]
    cuenta = Counter()
    for fila, otra in combinations(filas, 2):
        for n in (bits-1, bits, pasos):
            if fila[0][n] == otra[0][n]:
                cuenta['reunidas'] += 1
                continue
            for d in sorted({1, 2, n//2, n}):
                cotejar(fila, otra, n, d, cuenta)
                cotejar(otra, fila, n, d, cuenta)
    assert all(cuenta[k] for k in ('misma', 'tres', 'retorno', 'sin_cambios',
                                  'largas', 'corta', 'omite_final', 'inicio_distinto'))
    print('Orígenes 1 a', 2**bits-1, 'en ambos órdenes, longitudes', bits-1, bits, pasos)
    print('Separaciones sin repetir en {1, 2, piso(n/2), n}')
    print('Reunidas cuenta pares sin ordenar por longitud excluidos antes de elegir d')
    for clave, valor in sorted(cuenta.items()):
        print(clave, valor)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--bits', required=True, type=int)
    parser.add_argument('--pasos', required=True, type=int)
    opciones = parser.parse_args()
    ejecutar(opciones.bits, opciones.pasos)
