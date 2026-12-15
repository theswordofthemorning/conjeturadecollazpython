"""Invertir sólo el paso alternativo y acotar el resto de cada racha por congruencias."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from pathlib import Path
import json

from control_desplazados import reunir
from control_rama_impar import inversas
from verificar_bloques import avanza


def alternativa(palabra):
    # Aumentar en un impar el tramo previo cambia la potencia de tres
    # disponible, pero conserva este término racional en el objetivo.
    g = Fraction(-1)
    for letra in palabra:
        g = (3*g+1)/2 if letra == 'I' else g/2
    if letra == 'I':
        g *= 2
    elif (g.numerator+g.denominator)%3 == 0:
        g = (2*g-1)/3
    else:
        return None
    k = 1+palabra.count('I')-int(letra == 'P')
    assert g.denominator & (g.denominator-1) == 0
    return g, k


def descarta(g, h, p, k):
    # El resto se conoce módulo 3^k. Cada entrada impar gasta una cifra.
    resto = g.numerator*pow(g.denominator, -1, 3**k)%(3**k)
    pila = [(resto, k, p, 0)]
    while pila:
        y, u, v, j = pila.pop()
        if j+v > h+3:
            continue
        if (3**v << j) <= 9 << h or u == 0:
            return False
        pila.append((2*y, u, v, j+1))
        if y%3 == 2:
            pila.append(((2*y-1)//3, u-1, v-1, j+1))
    return True


def umbral(p):
    s = 'PI'+p
    dato = alternativa(s)
    if dato is None:
        return 1
    g, k = dato
    return next(a for a in range(1, 40) if descarta(g, 19+len(s)+a, 14+k+a, k+a))


@cache
def clase(a, p):
    palabra = 'PIPI'+'I'*a+'PI'+p
    k = len(palabra)
    x = 0
    for i, letra in enumerate(palabra):
        if avanza(x, i)[0]%2 != int(letra == 'I'):
            x += 1 << i
    bloque = (1 << (x^7)).to_bytes(1 << (k-3), 'little') if k <= 21 else None
    mascara = None if bloque is None else int.from_bytes(bloque*(1 << (21-k)), 'little')
    return 16+k, x, pow(3**13, -1, 1 << k), mascara


def visita(r, x, a, p):
    h, resto, inv, _ = clase(a, p)
    n = r+589824*((resto-x)*inv%(1 << (h-16)))
    y, w = avanza(n, h)
    assert w == 14+a+p.count('I')
    opciones = []
    if 3**(w+2) <= 9 << h:
        assert y < n
        opciones.append((0, y))
    if p[-1] == 'I' or y%3 == 2:
        if p[-1] == 'I':
            z, u = 2*y, w+2
        else:
            z, u = (2*y-1)//3, w+1
        for m, j, b in inversas(z, u, h-1):
            if m < n:
                opciones.append((j+1, m))
            else:
                assert b == 9 << (h-1) or opciones
    if opciones:
        j, m = min(opciones)
        assert 0 < m < n and avanza(m, j)[0] == y
        return [n, m, j, y]
    return None


def verificar(ruta):
    palabras = [''.join(p) for l in range(1, 5) for p in product('PI', repeat=l)]
    topes = {p: umbral(p) for p in palabras}
    print('Umbrales de exclusión del paso alternativo tras PI', topes, flush=True)
    assert max(topes.values()) == 19
    assert all(3**(14+9+p.count('I')) > 1 << (22+9+len(p)) for p in palabras)
    tabla = {r: [d for d, *_ in lista] for r, _, _, lista in map(
        json.loads, (ruta/'desplazados_20261215.jsonl').read_text().splitlines())}
    marcas = reunir(21, 128)
    padres = {r for r, tipo, *_ in map(json.loads, (ruta/'prefijos_pip_20261215.jsonl').read_text().splitlines())
              if tipo == 'I'}
    claves = sorted({(a, p) for _, filas in map(json.loads,
        (ruta/'tercera_pip_20261215.jsonl').read_text().splitlines()) for a, p, *_ in filas})
    propias, previas, comunes = Counter(), Counter(), Counter()
    extremos = []
    extras = 0
    for r, filas in map(json.loads, (ruta/'tercera_pip_20261215.jsonl').read_text().splitlines()):
        padres.remove(r)
        x, w = avanza(r, 16)
        assert w == 11
        union = 0
        for d in tabla[r]:
            union |= marcas[d]
        datos = {(a, p): fila for a, p, *fila in filas}
        assert len(datos) == len(filas)
        for a, p in claves:
            previas[a, p] += (clase(a, p)[3] & union).bit_count()
        for a in range(1, 19):
            cerradas = []
            for p in palabras:
                if a >= 9 and a >= topes[p]:
                    continue
                if any(p.startswith(t) for t in cerradas):
                    continue
                if a >= 9:
                    extras += 1
                v = visita(r, x, a, p)
                if v is None:
                    continue
                assert a <= 8
                cerradas.append(p)
                h, _, _, mascara = clase(a, p)
                u = mascara.bit_count()
                z = (mascara & union).bit_count()
                assert datos.pop((a, p)) == v+[u, z]
                propias[a, p] += u
                comunes[a, p] += z
                n, m, j, y = v
                if j > 2:
                    assert 9*m == 8*n+7 and j == h+3
                    assert {(b, l) for b, l, _ in inversas(y, avanza(n, h)[1]+2, h)} == {(m, j), (n, h)}
                    extremos.append((r, a, p, n, m, h, j, y))
        assert not datos
    assert not padres
    ganancia = 0
    for i, (fila, clave) in enumerate(zip(map(json.loads,
            (ruta/'cruce_tercera_pip_20261215.jsonl').read_text().splitlines()), claves, strict=True)):
        h = clase(*clave)[0]
        assert fila['indice'] == i and fila['plazo'] == h and fila['total'] == 1544 << (37-h)
        assert fila['formula'] == propias[clave] and fila['copa'] == previas[clave]
        assert fila['ambas'] == comunes[clave]
        ganancia += propias[clave]-comunes[clave]
    print('Inversiones adicionales entre a=9 y 18', extras)
    print('Extremos con visitante único', extremos)
    print('Clases nuevas en unidades de 2^21', ganancia, 'fracción entre los padres', Fraction(ganancia, 6800 << 21))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    verificar(parser.parse_args().ruta)
