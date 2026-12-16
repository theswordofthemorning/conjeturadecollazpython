"""Cotejo hacia delante de las familias y de las fechas que sobreviven."""
import argparse
import csv
import hashlib
import json
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from pathlib import Path

PLAZO = 24


def huella(ruta):
    return hashlib.sha256(ruta.read_bytes()).hexdigest()


def paso(n):
    return n//2 if n % 2 == 0 else (3*n+1)//2


def trayectoria(a, b, n):
    """Coeficientes de T^i(a+bt), para todo t natural."""
    datos = [(a, b)]
    for _ in range(n):
        assert b % 2 == 0
        b = b//2 if a % 2 == 0 else 3*b//2
        a = paso(a)
        datos.append((a, b))
    return datos


def inversa(k, z, j):
    if z % 3 == 0:
        return None
    if (z % 9 == 2 and z <= 9*k+2) or (z % 81 == 20 and z < 81*k+20):
        return j, z
    if j == PLAZO:
        return None
    if z % 3 == 2:
        visita = inversa(k, (2*z-1)//3, j+1)
        if visita is not None:
            return visita
    return inversa(k, 2*z, j+1)


def comprobar(tabla):
    with tabla.open(encoding='utf-8') as archivo:
        lector = csv.reader(archivo)
        assert next(lector) == ['s', 'f', 'j', 'base_k', 'paso_k', 'base_l', 'paso_l']
        filas = [tuple(map(int, fila)) for fila in lector]
    assert len(filas) == len(set(filas)) == 92
    codigos = set()
    for s, f, j, k, m, l, p in filas:
        assert 0 < k < m and 0 <= l < k and p <= m
        assert (81*k+21) % 2**(s+3) == 2**s*((f*3**s) % 8)
        assert (81*m) % 2**(s+3) == 0
        assert j <= PLAZO and j >= max(2*s+7, s+20)
        y = trayectoria(81*k+20, 81*m, s+3)
        a = trayectoria(81*l+20, 81*p, j)
        assert y[-1] == a[-1]
        assert y[-2][0] % 2 == 1 and a[-2][0] % 2 == 0
        codigos.add((k, m))
    assert len(codigos) == 92
    print('tabla', huella(tabla))
    print('familias por (s,f,j)', sorted(Counter(fila[:3] for fila in filas).items()))
    excluidas = set()
    for (k, m), (l, p) in combinations(sorted(codigos), 2):
        if (k-l) % gcd(m, p):
            continue
        if m > p:
            k, m, l, p = l, p, k, m
        assert p % m == 0 and l % m == k
        excluidas.add((l, p))
        print('contenida', (l, p), 'en', (k, m))
    clases = codigos-excluidas
    assert len(clases) == 90
    assert all((k-l) % gcd(m, p) for (k, m), (l, p) in combinations(clases, 2))
    tempranas = set()
    for k, m in sorted(clases):
        y = 81*k+20
        s = ((y+1) & (-y-1)).bit_length()-1
        for i in range(s+3):
            visita = inversa(k, y, 0)
            if visita is not None:
                j, a = visita
                assert i == 0 and j == 19 and a % 81 == 20
                p = 37748736
                assert p < m and a < y
                assert trayectoria(a, 81*p, j)[-1] == (y, 81*m)
                print('anticipada k m l p', k, m, (a-20)//81, p)
                tempranas.add((k, m))
                break
            y = paso(y)
    assert len(tempranas) == 4
    periodo = lcm(*(m for k, m in clases))
    for lista in (clases, clases-tempranas):
        fraccion = sum(Fraction(1, m) for k, m in lista)
        print('clases', len(lista), 'período', periodo, 'residuos', periodo*fraccion, 'fracción', fraccion)
    return filas, tempranas


def franja(h, ruta, filas, tempranas):
    esperadas = []
    for s, f, j, k, m, l, p in filas:
        primero = max(0, (2**h-k+m-1)//m)
        fin = (2**(h+1)-k+m-1)//m
        for t in range(primero, fin):
            i = 0 if (k, m) in tempranas else s+3
            esperadas.append((k+m*t, s, f, j, 81*(l+p*t)+20, i))
    datos = [tuple(map(int, linea.split())) for linea in ruta.read_text().splitlines()]
    assert datos == sorted(esperadas)
    indices = {fila[0] for fila in datos}
    print('h', h, 'huella', huella(ruta))
    print('filas', len(datos), 'índices', len(indices), 'primera en s+3',
          len({k for k, s, _, _, _, i in datos if i == s+3}))
    print('relojes (s, j)', sorted(Counter((s, j) for k, s, f, j, a, i in datos).items()))
    return indices


def pendientes(ruta, entradas, cruce):
    datos = [tuple(map(int, linea.split())) for linea in ruta.read_text().splitlines()]
    derechos = {k for k, x, y, directa in datos if y and not x and not directa}
    assert len(derechos) == 107524 and not entradas.intersection(derechos)
    antes = Counter()
    filtro = Counter()
    despues = Counter()
    por_rama = Counter()
    for k in derechos:
        z = 81*k+20
        s = ((z+1) & (-z-1)).bit_length()-1
        f = (3**s*((z+1) >> s)) % 8
        for i in range(PLAZO+1):
            if z % 3 == 2 and (i == 0 or i >= s+3):
                antes[i] += 1
                if i != s+3:
                    despues[i] += 1
                    filtro[i] += 1
                else:
                    assert f in (5, 7)
                    por_rama[s, f] += 1
                    if (s, f) in ((0, 5), (0, 7), (2, 5)):
                        filtro[i] += 1
            z = paso(z)
    assert sum(antes.values()) == 1625966
    print('a20', huella(ruta))
    print('consultas en s+3 por (s,f)', sorted(por_rama.items()))
    print('antes, tras las tres ramas, tras las clases',
          sum(antes.values()), sum(filtro.values()), sum(despues.values()))
    with cruce.open('w', encoding='utf-8') as archivo:
        for i in range(PLAZO+1):
            fila = dict(serie='tercer_paso', fecha='2026-12-16', indice=20, plazo=i,
                        total=len(derechos), formula=antes[i], copa=filtro[i], ambas=filtro[i])
            print(json.dumps(fila, separators=(',', ':')), file=archivo)
    print('cruce', huella(cruce))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for nombre in ('tabla', 'tercero20', 'tercero21', 'simultanea', 'cruce'):
        parser.add_argument(nombre, type=Path)
    args = parser.parse_args()
    filas, tempranas = comprobar(args.tabla)
    entradas = franja(20, args.tercero20, filas, tempranas)
    franja(21, args.tercero21, filas, tempranas)
    pendientes(args.simultanea, entradas, args.cruce)


if __name__ == '__main__':
    main()
