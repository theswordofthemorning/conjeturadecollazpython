"""Cruces sobre las mismas palabras y los mismos padres. La altura se mide por pendiente."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from pathlib import Path

from control_rama_impar import inversas
from control_salida_ocho import escribir
from verificar_bloques import avanza


def bits(mascara):
    while mascara:
        bit = mascara & -mascara
        yield bit.bit_length()-1
        mascara -= bit


@cache
def firmes(w, d):
    if d == 0:
        return 1
    return sum(1 << s for p in bits(firmes(w, d-1)) for s in [2*p, 2*p+1]
               if 3**(w+s.bit_count()) >= 1 << (16+d))


def ampliar(mascara):
    return sum(3 << (2*s) for s in bits(mascara))


def ejemplo(r, mascara):
    n = r+589824
    x, w = avanza(n, 17)
    y, v = avanza(n, 16)
    assert w == v == 11 and y == 2*x
    entradas = sorted(inversas(x, w+2, 17))
    assert entradas[-1] == (n, 17, 9 << 17)
    assert len(entradas) == 1+mascara
    print('Padre, origen, sitio en 17, inversas admisibles', r, n, x, entradas)


def ejecutar(ruta):
    pendientes = {}
    with (ruta/'fraccion_en_pie_20261215.jsonl').open() as archivo:
        for r, w, fila in map(json.loads, archivo):
            assert r not in pendientes and len(fila) == 10
            assert all(int(t, 16) == 0 for _, t in fila)
            pendientes[r] = w, [int(m, 16) for m, _ in fila]
    assert len(pendientes) == 6800
    pesos = Counter(w for w, _ in pendientes.values())
    for r in [91, 159]:
        ejemplo(r, pendientes[r][1][1])
    anteriores = Counter()
    primera = Counter()
    datos = {}
    with (ruta/'cruce_en_pie_20261215.jsonl').open('w') as cruces, (
            ruta/'peso_en_pie_20261215.jsonl').open('w') as tabla:
        for d in range(10):
            h = 16+d
            total = sum(c*firmes(w, d).bit_count() for w, c in pesos.items())
            previas = enlaces = 0
            unidos = Counter()
            por_padre = []
            for r, (w, fila) in pendientes.items():
                activas = firmes(w, d)
                viejas = ampliar(anteriores[r]) & activas
                nuevas = fila[d]
                assert not nuevas & (viejas | ~activas)
                todas = viejas | nuevas
                anteriores[r] = todas
                if nuevas and r not in primera:
                    primera[r] = h
                previas += viejas.bit_count()
                enlaces += todas.bit_count()
                por_padre.append((Fraction(todas.bit_count(), activas.bit_count()), r))
                for s in bits(todas):
                    unidos[w, s] += 1
            mixtos = 0
            por_peso = Counter()
            por_visita = Counter()
            for w, c in sorted(pesos.items()):
                for s in bits(firmes(w, d)):
                    v = w+s.bit_count()
                    e = unidos[w, s]
                    mixtos += 0 < e < c
                    por_peso[v] += c
                    por_visita[v] += e
                    escribir(tabla, [h, s, v, c, e])
                    datos[h, s, v] = c, e
            assert sum(por_peso.values()) == total and sum(por_visita.values()) == enlaces
            print('H, vivas, anteriores, nuevas, F, grupos mixtos', h, total, previas,
                  enlaces-previas, enlaces, mixtos)
            if d > 0:
                escribir(cruces, dict(serie='cruce_en_pie', fecha='2026-12-15', indice=h,
                                      plazo=h-1, total=total, formula=previas,
                                      copa=enlaces, ambas=previas))
    print('Peso en 25, vivas, enlaces, 25 veces enlaces menos vivas')
    for v in sorted(por_peso):
        print(v, por_peso[v], por_visita[v], 25*por_visita[v]-por_peso[v])
    print('Extremos por padre en 25', min(por_padre), max(por_padre))
    print('Grupos de toda la tabla', len(datos))
    assert len(primera) == len(pendientes)
    assert primera == {r: h for r, h, *_ in map(json.loads,
                        (ruta/'enlace_previo_20261215.jsonl').read_text().splitlines())}


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    ejecutar(parser.parse_args().ruta)
