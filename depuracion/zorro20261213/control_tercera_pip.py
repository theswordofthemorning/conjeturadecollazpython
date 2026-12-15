"""Cuatro entradas después de PI. Fijar el mismo origen en la inversión y el solape."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
from pathlib import Path
import json

from control_rama_impar import inversas
from control_reloj_minimo import alzar
from control_salida_ocho import escribir
from verificar_bloques import avanza, clasificar
from verificar_desplazados import encuentros

BASE = Fraction(87958918273367, 233646220902400)


@cache
def mascara(resto, cifras):
    bloque = (1 << resto).to_bytes(1 << (cifras-3), 'little')
    return int.from_bytes(bloque*(1 << (21-cifras)), 'little')


def primeras(r, x, a, union):
    n, y, w = alzar(r, x, 11, 6+a, 6*(1 << (a+2))-3)
    assert avanza(n, 22+a) == (y, w) and w == 14+a
    pendientes = [('', n, y, w)]
    for l in range(1, 5):
        siguientes = []
        h = 22+a+l
        for palabra, b, sitio, peso in pendientes:
            for e in (0, 1):
                i = e ^ (sitio%2)
                N = b+(9 << (h-1))*i
                X = sitio+3**(peso+2)*i
                Y = X//2+e*(X+1)
                V = peso+e
                assert avanza(N, h) == (Y, V)
                p = palabra+'PI'[e]
                f = clasificar(N, h, Y, V+2)
                assert f in (0, 2)
                if l == 1:
                    assert bool(f) == (a == 1 and p == 'P')
                if not f:
                    siguientes.append((p, N, Y, V))
                    continue
                j, m = min((j, m) for m, j, _ in inversas(Y, V+2, h) if m < N)
                resto = avanza(N, 16)[0]%(1 << (h-16))
                propias = 1 << (37-h)
                comunes = (mascara(resto, h-16) & union).bit_count()
                yield [a, p, N, m, j, Y, propias, comunes]
        pendientes = siguientes


def comparar(ruta, tabla, marcas):
    # Se vuelve a la población de cada palabra, incluidos los padres
    # que no tienen su primera F exactamente aquí.
    palabras = {}
    objetivos = []
    for r, filas in map(json.loads, (ruta/'tercera_pip_20261215.jsonl').read_text().splitlines()):
        objetivos.append(r)
        for a, p, n, *_ in filas:
            if (a, p) not in palabras:
                k = 6+a+len(p)
                palabras[a, p] = mascara(avanza(n, 16)[0]%(1 << k), k)
    previas = Counter()
    for r in objetivos:
        union = 0
        for d in tabla[r][1]:
            union |= marcas[d]
        for clave, m in palabras.items():
            previas[clave] += (m & union).bit_count()
    return previas


def calcular(ruta):
    tabla = {r: (x, [d for d, *_ in lista]) for r, x, _, lista in map(
        json.loads, (ruta/'desplazados_20261215.jsonl').read_text().splitlines())}
    marcas = encuentros(21, 128)
    grupos = Counter()
    cantidad = Counter()
    solape = Counter()
    reloj = Counter()
    ejemplos = {}
    with (ruta/'tercera_pip_20261215.jsonl').open('w') as salida:
        for r, tipo, *datos in map(json.loads, (ruta/'prefijos_pip_20261215.jsonl').read_text().splitlines()):
            if tipo != 'I':
                continue
            x, distancias = tabla[r]
            union = 0
            for d in distancias:
                union |= marcas[d]
            filas = []
            for a in range(1, 9):
                for fila in primeras(r, x, a, union):
                    _, p, n, m, j, y, u, v = fila
                    grupos[a, p] += 1
                    cantidad[a, p] += u
                    solape[a, p] += v
                    reloj[a, p, j] += 1
                    ejemplos.setdefault((a, p), (r, n, m, j, y))
                    filas.append(fila)
            escribir(salida, [r, filas])
    previas = comparar(ruta, tabla, marcas)
    nuevas = 0
    altas = 0
    with (ruta/'cruce_tercera_pip_20261215.jsonl').open('w') as salida:
        for i, (a, p) in enumerate(sorted(grupos)):
            c, u, v = grupos[a, p], cantidad[a, p], solape[a, p]
            h = 22+a+len(p)
            t = 1544 << (37-h)
            firme = 3**(14+a+p.count('I')) > 1 << h
            nuevas += u-v
            altas += (u-v)*firme
            js = [(j, k) for (b, q, j), k in reloj.items() if (b, q) == (a, p)]
            print(i, a, p, 'padres, H, relojes, propias, comunes, nuevas', c, h, js, u, v, u-v)
            if c < 100:
                print('Ejemplo', ejemplos[a, p])
            escribir(salida, dict(serie='tercera_pip', fecha='2026-12-15', indice=i, plazo=h,
                                  total=t, formula=u, copa=previas[a, p], ambas=v))
    print('Ganancia en 2^21, de ella en pie', nuevas, altas)
    print('Unión en el primer paso', BASE+Fraction(cantidad[1, 'P']-solape[1, 'P'], 6800 << 21))
    final = BASE+Fraction(nuevas, 6800 << 21)
    print('Unión final', final, float(100*final))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    calcular(parser.parse_args().ruta)
