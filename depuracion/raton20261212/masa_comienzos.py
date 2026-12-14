"""Medida de las coincidencias en la subida después del paso cinco."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import comb

from cotejar_tres_unos import caminar
from clases_inicio import directos


def referencias(Emax):
    """Separar la primera desviación por la entrada par contra la referencia −1."""
    def crecer(E, z, v):
        if z % 3 == 0:
            return
        for f in range(0 if v else 1, Emax-E+1):
            w, residuo = divmod(2**(f+1)*z+1, 3)
            if not residuo:
                assert 1 < w < 2**(E+f)
                yield E+f, w, v+1
                yield from crecer(E+f, w, v+1)

    return [(0, 1, 0), *crecer(0, 1, 0)]


def contraste(Emax):
    """Hacia delante por 3z−1, con todas las divisiones intermedias."""
    salida = [(0, 1, 0)]
    for origen in range(3, 2**Emax, 2):
        E, v, z = 0, 0, origen
        while z != 1 and E <= Emax:
            z = (3*z-1)//2
            v += 1
            while z % 2 == 0:
                z //= 2
                E += 1
        if E <= Emax:
            salida.append((E, origen, v))
    return salida


def continuaciones(D, maximo):
    """Numerador con denominador 3^D de la masa libre a cada umbral t,g."""
    tabla = [[0]*(maximo+1) for _ in range(7)]
    tres = [3**i for i in range(D+7)]
    for d in range(D+1):
        sufijo = [0]*(d+2)
        c = 1
        for s in range(d, -1, -1):
            sufijo[s] = sufijo[s+1]+c*tres[D-s]
            c = c*s//(d-s+1)
        a = 0
        for t in range(maximo+1):
            while a <= d+6 and tres[a] <= 2**(d+t):
                a += 1
            for g in range(1, 7):
                tabla[g][t] += sufijo[min(d+1, max(0, a-g))]
    return tabla


def sufijos(g, L):
    """Palabras con g unos iniciadas por uno. Sólo interesa el resto final."""
    q = 3**g
    medio = (q+1)//2
    niveles = [Counter() for _ in range(g+1)]
    niveles[1][medio] = 1
    tabla = []
    for largo in range(1, L+1):
        if largo >= g:
            assert sum(niveles[g].values()) == comb(largo-1, g-1)
            tabla.append((largo, niveles[g]))
        nuevos = [Counter() for _ in range(g+1)]
        for s in range(1, g+1):
            for y, cuenta in niveles[s].items():
                nuevos[s][y*medio % q] += cuenta
                if s < g:
                    nuevos[s+1][(3*y+1)*medio % q] += cuenta
        niveles = nuevos
    return tabla


def pocos(p, g, Emax):
    """Peso total menor que g. Los caminos de ganancia >1 tienen largo corto."""
    q = 3**g
    clases = Counter()
    for d in range((3**(g-1)).bit_length()):
        for k in range(2**d):
            y, s = caminar(p+q*k, d)
            if s < g:
                for E in range(Emax+1):
                    if 3**s <= 2**(d+E):
                        break
                    clases[E, y % q] += 3**(g-s)
    return clases


def cotas(E, L, D):
    # Restos de las tres sumas, con cotas independientes del módulo y la fila.
    assert E >= 2 and L >= 12 and D >= 1
    assert Fraction(5, 4)**8 / Fraction(3, 2)**5 < Fraction(39, 40)**8
    assert Fraction(2, 3)**5 < Fraction(4, 5)**8
    referencias_largas = Fraction(50, 2**E)
    palabras_largas = 120*Fraction(39, 40)**(D+1)
    razon = Fraction(L+1, 4*(L-4))
    sufijos_largos = 150*3**6 * Fraction(comb(L, 5), 4**(L+1))/(1-razon)
    return referencias_largas, palabras_largas, sufijos_largos


def calcular(E, L, D):
    referencias_cortas = referencias(E)
    assert len({z for _, z, _ in referencias_cortas}) == len(referencias_cortas)
    libre = continuaciones(D, E+L)
    base = 3**D
    resultados = []
    for g in range(1, 7):
        q = 3**g
        finales = sufijos(g, L)
        comun = {}
        for r in range(1, 97):
            p, s = caminar(r, 5)
            if s+1 != g:
                continue
            pocos_unos = pocos(p, g, E)
            total = primero = 0
            for e, z, _ in referencias_cortas:
                dest = (2**e*(p+1)-z) % q
                if (e, dest) not in comun:
                    comun[e, dest] = sum(c[dest]*libre[g][largo+e] for largo, c in finales)
                valor = comun[e, dest]+pocos_unos[e, dest]*base
                if not e:
                    primero = valor
                total += valor
            resultados.append((r, Fraction(primero, q*base), Fraction(total, q*base)))
    return sorted(resultados)


directos_memoria = lru_cache(maxsize=None)(directos)


def mejorar(primero, p, g, corto):
    """Se elimina multiplicidad sólo en la llegada al sitio P."""
    if (p, g) == (2, 1):
        return Fraction(41, 48)
    if p+1 != 3**g and (p, g) != (1, 1):
        return primero
    masa, medida = directos_memoria(p, g, corto)
    assert 0 <= medida <= masa <= primero
    factor = Fraction(2, 3) if p+1 == 3**g else Fraction(1)
    return medida+factor*(primero-masa)


def verificar_pesos():
    """Palabras enteras en todos los casos cortos, con y sin separar el sufijo."""
    E, L, D = 5, 11, 8
    libre = continuaciones(D, L+E)
    for g in range(1, 7):
        q = 3**g
        suf = dict(sufijos(g, L))
        for largo, tabla in suf.items():
            # Todas las paridades cuyo primer paso es impar.
            reales = Counter()
            for semilla in range(1, 2**largo, 2):
                y, s = caminar(semilla, largo)
                if s == g:
                    reales[y % q] += 1
            assert tabla == reales
        for t in range(L+E+1):
            masa = 0
            for d in range(D+1):
                for semilla in range(2**d):
                    _, s = caminar(semilla, d)
                    if 3**(s+g) > 2**(d+t):
                        masa += 3**(D-s)
            assert masa == libre[g][t]
    for r in range(1, 97):
        p, s = caminar(r, 5)
        g = s+1
        q = 3**g
        escaso = pocos(p, g, E)
        suf = dict(sufijos(g, L))
        for e in range(E+1):
            completo = Counter()
            for d in range(1, D+1):
                for k in range(2**d):
                    y, t = caminar(p+q*k, d)
                    if 3**t > 2**(d+e):
                        completo[y % q] += 3**(D+g-t)
            suma = Counter({y: valor*3**D for (a, y), valor in escaso.items() if a == e})
            for largo in range(g, D+1):
                num = sum(comb(d, t)*3**(D-t)
                          for d in range(D-largo+1) for t in range(d+1)
                          if 3**(t+g) > 2**(d+largo+e))
                suma.update({y: n*num for y, n in suf[largo].items() if num})
            assert completo == suma


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--exceso", type=int, required=True)
    argumentos.add_argument("--sufijo", type=int, required=True)
    argumentos.add_argument("--libre", type=int, required=True)
    argumentos.add_argument("--contraste", type=int, required=True)
    argumentos.add_argument("--directos", type=int, required=True)
    opciones = argumentos.parse_args()
    E, L, D = opciones.exceso, opciones.sufijo, opciones.libre
    if not __debug__ or not 2 <= opciones.contraste <= E or not 1 <= opciones.directos <= min(L, D):
        raise ValueError("Se requieren aserciones y contraste entre 2 y el exceso")
    verificar_pesos()
    assert sorted(referencias(opciones.contraste)) == sorted(contraste(opciones.contraste))
    def techo(x):
        return -(-10**8*x.numerator//x.denominator)
    errores = cotas(E, L, D)
    print("E L D", E, L, D, "cotas de errores en cienmillonésimas", *map(techo, errores))
    print("r cabeza_con_repeticion total_sin_colas total_corregido_con_colas, en cienmillonésimas redondeadas arriba")
    for r, primero, total in calcular(E, L, D):
        p, s = caminar(r, 5)
        corregido = mejorar(primero, p, 1+s, opciones.directos)
        print(r, techo(primero), techo(total), techo(total-primero+corregido+sum(errores)))


if __name__ == "__main__":
    ejecutar()
