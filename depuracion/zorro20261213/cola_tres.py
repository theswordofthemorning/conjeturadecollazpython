"""Techo de visitas con dos relojes libres a tres sitios de la fecha 16."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from pathlib import Path

from visitas_tres import leer, PASO


def cola(l, corte, agotados=14):
    # x=u+2^(16+l)t. Tras s inversiones impares se ha fijado t módulo 3^s.
    # Se cuentan las primeras pendientes inferiores a 1 tras el corte ternario.
    estados = {0: 1}
    cruces = Counter()
    for j in range(1, corte+1):
        activos = Counter()
        for s, cantidad in estados.items():
            activos[s] += cantidad
            if 2**(l+j) < 3**(s+3):
                if s+1 > agotados:
                    cruces[s+1] += cantidad
            else:
                activos[s+1] += cantidad
        estados = activos
    resto = sum(F(81*3**s*v, 4**(l+corte)) for s, v in estados.items())
    return sum(F(v, 3**s) for s, v in cruces.items())+resto


def frontera(n, x, p, tope):
    # Los contadores positivos indican l. Los negativos indican cuántas
    # inversiones impares faltan en la frontera j+e=16+tope.
    pila = [(x, p, 0)]
    pagos = Counter()
    while pila:
        u, e, j = pila.pop()
        pendiente = 2**j*3**e
        if pendiente <= PASO:
            if u < n:
                return Counter()
            assert pendiente == PASO
        if e == 0:
            assert 4 <= j-16 <= tope
            pagos[j-16] += 1
        elif u % 3 == 0:
            continue
        elif j+e == 16+tope:
            pagos[-e] += 1
        else:
            pila.append((2*u, e, j+1))
            if u % 3 == 2:
                pila.append(((2*u-1)//3, e-1, j+1))
    return pagos


def limites(ruta, tope, corte):
    assert tope >= 12 and corte >= 14
    unidad = 10**12

    @lru_cache(None)
    def cota(i):
        v = cola(i, corte) if i > 0 else F(81, 4**tope)*F(16, 15)**(-i)
        return -(-unidad*v//1)

    for i in range(4, tope+1):
        print('l, cota por billón', i, cota(i))
    datos = {}
    for n, (x, p, izq) in leer(ruta).items():
        sitios = [(x, p), (3*x+x % 3, p+1)]
        if not izq:
            sitios.append((x//3, p-1))
        total = 0
        for y, e in sitios:
            for i, veces in frontera(n, y, e, tope).items():
                total += veces*cota(i)
        datos[n] = total
    return datos, unidad


def informe(ruta, archivo, tope, corte):
    cotas, unidad = limites(ruta, tope, corte)
    peor, suma, t = (F(0), 0), F(0), 0
    for linea in archivo.read_text(encoding='utf8').splitlines():
        n, vivos, b, c, d = map(int, linea.split())
        maximo = F(b+c+d, 3**14)+F(cotas.pop(n), unidad)
        peor = max(peor, (maximo, n))
        assert maximo < 1
        suma += vivos*(1-maximo)
        t += vivos
    assert not cotas and t == 34575106
    print('Máximo en un padre por cien millones y resto', -(-10**8*peor[0]//1), peor[1])
    print('Cota superior conjunta por cien millones', 10**8-(10**8*suma//(6800*2**14)))


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--ruta', required=True, type=Path)
    p.add_argument('--archivo', required=True, type=Path)
    p.add_argument('--tope', required=True, type=int)
    p.add_argument('--corte', required=True, type=int)
    informe(**vars(p.parse_args()))
