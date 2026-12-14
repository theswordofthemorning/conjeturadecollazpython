"""Cota sobre el visitante adicional de MARGEN_VARIABLE.md. Sólo enteros y Fraction."""

import argparse
from collections import Counter
from fractions import Fraction
from functools import lru_cache

from cortes_ampliados import Z
from precoces_doce import buscar, origen


def referencias(hasta):
    """Magnitudes que alcanzan -1 con exactamente v entradas pares."""
    nivel = {1}
    for v in range(hasta):
        yield v, nivel
        hijos = set()
        for n in nivel:
            w = 2*n
            while True:
                hijos.add(w)
                if w % 3 != 1:
                    break
                w = (2*w + 1)//3
        nivel = hijos


def admite(b, v):
    """Recorrido directo con un contador de pares, deteniendo en el primer 1."""
    while b > 1 and v >= 0:
        if b % 2:
            b = (3*b-1)//2
        else:
            b //= 2
            v -= 1
    return b == 1 and v == 0


@lru_cache(None)
def extra(t, y, h, s, pasos):
    """Tras la frontera. Quedan t trits conocidos y ganancia relativa 3^s/2^h."""
    if 3**s * 2**max(0, -h) > 2**max(0, h):
        return Fraction(1)
    if t and y % 3 == 0:
        return Fraction(0)
    tope = min(Fraction(1), Fraction(3**(t+2*s), 4**h))
    if pasos == 0:
        return tope
    par = extra(t, 2*y % 3**t, h+1, s, pasos-1)
    if t == 0:
        impar = extra(0, 0, h+1, s+1, pasos-1)/3
    elif y % 3 == 2:
        impar = extra(t-1, (2*y-1)//3, h+1, s+1, pasos-1)
    else:
        impar = Fraction(0)
    return min(tope, par + impar)


def recorre(y, faltan, libres, h, cuenta):
    if faltan == 0:
        cuenta[0, h, y % 9] += 1
        return
    if y % 3 == 0:
        return
    if libres <= 0:
        cuenta[faltan, h, 0] += 1
        return
    recorre(2*y, faltan, libres-1, h+1, cuenta)
    if y % 3 == 2:
        recorre((2*y-1)//3, faltan-1, libres-1, h+1, cuenta)


def bloques(y, faltan, libres, h, cuenta):
    """Control por grupos de duplicaciones seguidos de una inversión impar."""
    if not faltan:
        cuenta[0, h, y%9] += 1
    elif y%3:
        pares = max(0, libres)
        cuenta[faltan, h+pares, 0] += 1
        for j in range(3-y%3, pares+1, 2):
            bloques((2**j*y-1)//3, faltan-1, libres-j, h+j, cuenta)


def valor(cuenta, pasos):
    resultado = Fraction(0)
    for (r, h, y), n in cuenta.items():
        if r == 0:
            resultado += n * extra(2, y, h, 0, pasos)
        else:
            resultado += 9*n * Fraction(1, 4)**h * Fraction(4, 15)**r
    return resultado


def grupo(u, grados, profundidad, kmax, pasos):
    cuenta = Counter()
    segunda = Counter()
    for v, nivel in grados:
        s = 12+v
        modulo = 3**(s+2)
        for k in range(-1, kmax):
            base = 3**v * (Z + 9**6*u) * pow(2, k, modulo)
            for b in nivel:
                y = (base-b) % modulo
                recorre(y, s, profundidad-v-k, k-18, cuenta)
                bloques(y, s, profundidad-v-k, k-18, segunda)
    assert cuenta == segunda
    cota = valor(cuenta, pasos)
    assert cota <= valor(segunda, pasos//2)
    return cota


def techo(x, escala=10**9):
    return -((-x*escala)//1)


def separar(cotas):
    """Condicionar por los restos de X. Usar techos enteros de la tabla publicada."""
    reglas = buscar(35)
    temprano = Counter()
    for (d, u) in reglas:
        temprano[origen(u) % 96] += 3**(11-d)
    assert temprano == {59: 59049, 91: 24322, 27: 5565}
    bajo, alto = Fraction(6555, 131072), Fraction(59023193, 10**9)
    assert sum(temprano.values()) == 88936
    for clases in ((59,), (91,), (27,), (91, 27), (59, 91, 27)):
        trits = [i for i in range(9) if origen(i) % 96 in clases]
        assert len(trits) == 3*len(clases)
        previo = Fraction(sum(temprano[n] for n in clases), len(clases)*3**10)
        libre = 1-Fraction(sum(cotas.get(i, 10**9) for i in trits), len(trits)*10**9)
        minimo = 1-(1-previo)*(1-bajo)
        maximo = 1-libre*(1-alto)
        assert previo+libre <= 1
        print(f"x mod 96 ∈ {clases}, P={previo}, libre≥{libre}, "
              f"cobertura por 10000 en [{minimo*10000//1},{techo(maximo, 10000)}]")


def ejecutar():
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--profundidad", type=int, required=True)
    argumentos.add_argument("--pasos-extra", type=int, required=True)
    argumentos.add_argument("--contraste", type=int, required=True)
    opciones = argumentos.parse_args()
    if not __debug__ or min(vars(opciones).values()) < 0:
        raise ValueError("Se requieren las aserciones de Python y parámetros no negativos")
    vmin, kmin, fin = 20, 15, 32
    grados = []
    tamanos = []
    for v, nivel in referencias(fin):
        if v < vmin:
            grados.append((v, nivel))
        if v <= opciones.contraste:
            assert nivel == {b for b in range(1, 2**v+1) if admite(b, v)}
        assert max(nivel) <= 2**v
        tamanos.append(len(nivel))
    print(f"Magnitudes v=0..{fin-1}:", tamanos)
    p = Fraction(4, 15)
    factor = 9 * 4**18 * p**12
    cola_v = factor * Fraction(16, 3) * (
        sum(tamanos[v]*p**v for v in range(vmin, fin)) + (2*p)**fin/(1-2*p))
    cola_k = factor * Fraction(4, 3) * Fraction(1, 4)**kmin / (1-2*p)
    print("Techos en milmillonésimas")
    print(f"v≥{vmin}: {techo(cola_v)}, k≥{kmin}: {techo(cola_k)}")
    total = Fraction(4)
    cotas = {}
    for u in (0, 3, 2, 5, 8):
        cota = grupo(u, grados, opciones.profundidad, kmin, opciones.pasos_extra)
        conjunto = cota + cola_v + cola_k
        print(f"u≡{u} mod 9, truncada={techo(cota)}, con colas={techo(conjunto)}", flush=True)
        total += min(1, conjunto)
        cotas[u] = min(10**9, techo(conjunto))
    supervivencia = 1-total/9
    print("Fracción protegida ≥", supervivencia*10**9//1, "/ 1000000000")
    if opciones.profundidad >= 30 and opciones.pasos_extra >= 36:
        assert supervivencia >= Fraction(441874254, 10**9)
        separar(cotas)


if __name__ == "__main__":
    ejecutar()
