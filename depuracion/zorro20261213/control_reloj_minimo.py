"""Menor reloj del visitante en la primera fecha o en cualquier fecha hasta H."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from control_peso_en_pie import ampliar, bits, firmes
from control_salida_ocho import escribir
from verificar_bloques import avanza


def minimo(n, h, y, p):
    modulo = 9 << h
    pila = [(y, 0, 0, 3**p)]
    mejor = h+4
    candidato = None
    while pila:
        m, j, w, paso = pila.pop()
        if j >= mejor:
            continue
        if paso < modulo or paso == modulo and m < n:
            assert 0 < m < n and avanza(m, j) == (y, w)
            candidato = j, m, w
            mejor = j
            continue
        if w == p or m%3 == 0:
            continue
        pares = 0 if m%3 == 2 else 1
        while j+pares+p-w <= h+3 and j+pares+1 < mejor:
            x = ((m << (pares+1))-1)//3
            pila.append((x, j+pares+1, w+1, (paso//3) << (pares+1)))
            pares += 2
    assert candidato is not None
    return candidato


def alzar(r, x, w, d, s):
    for i in range(d):
        a = s >> (d-1-i) & 1
        b = a ^ (x & 1)
        r += b*(589824 << i)
        x += b*3**(w+2)
        x = x//2+a*(x+1)
        w += a
    return r, x, w


def comparar(ruta):
    por_reloj = Counter()
    ahorro = Counter()
    tardias = []
    extremos = []
    with (ruta/'reloj_minimo_20261215.jsonl').open('w') as f:
        for r, w0, fila in map(json.loads, (ruta/'fraccion_en_pie_20261215.jsonl').read_text().splitlines()):
            x0, u = avanza(r, 16)
            assert w0 == u
            anterior = {}
            for d, (m, t) in enumerate(fila):
                h = 16+d
                clase = ampliar(sum(1 << s for s in anterior)) & firmes(w0, d) | int(m, 16)
                assert not int(t, 16)
                nueva = {}
                for s in bits(clase):
                    n, x, w = alzar(r, x0, w0, d, s)
                    j, b, v = minimo(n, h, x, w+2)
                    if s//2 in anterior:
                        H, J, G, K = anterior[s//2]
                        if j < K:
                            G, K = h, j
                    else:
                        H, J, G, K = h, j, h, j
                        if j > h:
                            tardias.append([r, s, h, j, n, b, x, w, v])
                    nueva[s] = H, J, G, K
                    if h == 25:
                        por_reloj[J, K] += 1
                        ahorro[J-K] += 1
                        if J-K == 17:
                            extremos.append([r, s, n, H, J, G, K])
                anterior = nueva
            escribir(f, [r, [[s, *datos] for s, datos in anterior.items()]])
    total = sum(ahorro.values())
    assert total == 357070 and min(ahorro) == 0
    with (ruta/'cruce_reloj_minimo_20261215.jsonl').open('w') as f:
        for j in range(29):
            primero = sum(n for (a, _), n in por_reloj.items() if a <= j)
            libre = sum(n for (_, b), n in por_reloj.items() if b <= j)
            escribir(f, dict(serie='reloj_minimo', fecha='2026-12-15', indice=j, plazo=25,
                             total=total, formula=primero, copa=libre, ambas=primero))
    print('Total, mejoran, reloj máximo', total, total-ahorro[0], max(j for _, j in por_reloj))
    print('Ahorro de pasos, clases', sorted(ahorro.items()))
    print('Primeras visitas con J mayor que H', tardias)
    print('Máximo ahorro, cantidad y ejemplo', len(extremos), extremos[:1])


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    comparar(parser.parse_args().ruta)
