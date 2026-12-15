"""Descontar las reuniones anteriores en los 30 prefijos de los mínimos."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import json
from pathlib import Path

from control_copa_radios import contar, estado
from control_desplazados import binario
from control_salida_ocho import escribir
from verificar_bloques import avanza

BASE = Fraction(88272013746279, 233646220902400)
PADRE = 589824
TOTAL = 6800 << 41


def datos(ruta, nombre):
    return map(json.loads, (ruta/(nombre+'_20261215.jsonl')).read_text().splitlines())


def valor(x):
    return (x & -x).bit_length()-1


def prefijos(ruta):
    vistos = []
    for r, c, H, N, M, _, _, a, b in datos(ruta, 'minimos_extremos'):
        if not (a and b):
            continue
        h = H-2
        n = N%(9 << h)
        m = (8*n+c)//9
        assert 9*M-8*N == 9*m-8*n == c
        x, w = avanza(n, h)
        y, p = avanza(m, h+3)
        assert (y == 3*x+2 and p == w+3) or (x == 3*y+2 and p == w+1)
        if x < y:
            assert 0 < (x-2)//3 < n and 3**(w+1) <= 9 << h
        elif n == 23766463:
            assert avanza(16919679, 14) == (3*x+2, 12)
            assert 2**14*3**(w+3-12) <= 9 << h
        assert all((n-v)%(9 << min(h, j)) for v, j in vistos)
        vistos.append((n, h))
        yield c, h, n, m, x, w, x < y or n == 23766463


def grande(h, n, x, w, d, plena):
    # Fracción del prefijo ganada también por el radio de plazo 52.
    pasos = 52-h

    def coinciden(t, i):
        z, _ = avanza(n+(9*t << h), 16)
        g, D = estado(z, d, h+i-16)
        return contar(g, D, pasos-i)

    if plena:
        return Fraction(coinciden(0, 0), 1 << pasos)
    comunes = 0
    for a in range(pasos-1):
        # T^(h+a)(N)+1 debe valer 1 módulo 4 para dar PP.
        t = ((3**a << a)-x-1)*pow(3, -w-2, 4 << a)%(4 << a)
        assert avanza(n+(9*t << h), h+a)[0]%4 == 0
        comunes += coinciden(t, a+2)
    t = (-x-1)*pow(3, -w-2, 1 << (pasos-1))%(1 << (pasos-1))
    return Fraction(2*comunes+coinciden(t, pasos-1), 2 << pasos)


def nivel(W, k):
    assert W%3**k == 0
    x, u = avanza(W-1, 21)
    y, v = avanza(W//3**k-1, 21)
    return x == y and u+k == v


def directo(h, n, plena, distancias, niveles, pip):
    z, _ = avanza(n, 16)
    s = valor(z+1)
    assert s < h-16 and 16+s+1 <= h
    L = max(h, 37 if distancias else h, 37+s if s else h, 42 if pip else h)
    total = 0
    for i in range(1 << (L-h)):
        N = n+(9*i << h)
        Z, _ = avanza(N, 16)
        W = avanza(Z, s)[0]+1
        if pip:
            assert Z%16 == 2 and valor(avanza(N, 20)[0]+1) == 1
            U = avanza(N, 21)[0]+1
            assert U%4 == 3
        previo = any(avanza(Z, 21) == avanza(Z+d, 21) for d in distancias)
        previo |= any(k <= s and nivel(W, k) for k in niveles)
        previo |= pip and (nivel(U, 1) or nivel(U, 2))
        if not previo:
            continue
        a = valor(avanza(N, h)[0]+1)
        if plena:
            total += 2
        elif a+2 > L-h:
            total += 1
        elif avanza(N, h+a)[0]%4 == 0:
            total += 2
    return Fraction(total, 2 << (L-h))


def calcular(ruta):
    cortas = {r: [d for d, *_ in l] for r, _, _, l in datos(ruta, 'desplazados')}
    largas = {r: f[1] for r, _, _, _, _, _, f, _ in datos(ruta, 'radios_minimos')}
    niveles = {r: [i for i, v in enumerate(s, 1) if v] for r, *s in datos(ruta, 'vecinos')}
    seis = {f[3] for f in datos(ruta, 'visitas_menos_uno')}
    tipos = {r: tipo for r, tipo, *_ in datos(ruta, 'prefijos_pip')}
    derechos = {r for r, vs, *_ in datos(ruta, 'niveles_pip') if vs}
    grupos = Counter()
    with (ruta/'treinta_calendarios_20261215.jsonl').open('w') as f:
        for c, h, n, m, x, w, plena in prefijos(ruta):
            r = n%PADRE
            z, v = avanza(n, 16)
            s = valor(z+1)
            k = min(niveles[r])
            assert not (binario(r%65536) >> (z%8) & 1)
            pip = v == 11 and z%8 == 2
            masa = 1 << (57-h)
            propia = masa if plena else masa//2
            if c == 7:
                assert pip and tipos[r] == 'C'
                cruce = Fraction(1)
            else:
                assert r not in seis and (not pip or (tipos[r] == 'I' and r not in derechos))
                if r in largas and s < k:
                    assert not cortas[r] and not pip
                    cruce = grande(h, n, x, w, largas[r], plena)
                else:
                    cruce = directo(h, n, plena, cortas[r], niveles[r], pip)
            assert (masa*cruce).denominator == 1
            comun = int(masa*cruce)
            assert 0 <= comun <= propia
            grupos[c, 'filas'] += 1
            grupos[c, 'plenas'] += int(plena)
            grupos[c, 'previas'] += comun
            grupos[c, 'propias'] += propia
            escribir(f, [r, h, n, m, c, int(plena), propia, comun])
    nuevo = 0
    print('Término, filas, completas, propias, solape y nuevas')
    with (ruta/'cruce_treinta_calendarios_20261215.jsonl').open('w') as f:
        for c in (27, -17, -33, 15, 7):
            filas, plenas, q, p = (grupos[c, v] for v in ('filas', 'plenas', 'previas', 'propias'))
            print(c, filas, plenas, p, q, p-q)
            nuevo += p-q
            escribir(f, dict(serie='treinta_calendarios', fecha='2026-12-15', indice=c%9, plazo=1,
                              total=TOTAL, formula=int(TOTAL*BASE), copa=p, ambas=q))
    print('Aumento', nuevo, Fraction(nuevo, TOTAL))
    u = BASE+Fraction(nuevo, TOTAL)
    print('Unión', u, float(100*u), 'Global', 1-(1-u)*Fraction(6800, PADRE))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    calcular(parser.parse_args().ruta)
