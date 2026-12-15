"""Revisar los relojes mínimos por todas las inversiones de cada origen físico."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from control_rama_impar import inversas
from verificar_bloques import avanza
from verificar_enlace_previo import M


def verificar(ruta, pendientes):
    tablas = {r: [int(m, 16) for m, _ in f] for r, _, f in map(
        json.loads, (ruta/'fraccion_en_pie_20261215.jsonl').read_text().splitlines())}
    padres = set(json.loads(pendientes.read_text()))
    cruce = Counter()
    visitantes = Counter()
    ejemplos = []
    for r, filas in map(json.loads, (ruta/'reloj_minimo_20261215.jsonl').read_text().splitlines()):
        padres.remove(r)
        esperadas = {s: (h, j, g, k) for s, h, j, g, k in filas}
        assert len(esperadas) == len(filas)
        for i in range(512):
            n = r+M*i
            x, w = avanza(n, 16)
            s = 0
            primero = None
            sitios = []
            for h in range(16, 26):
                if 3**w < 1 << h:
                    break
                if tablas[r][h-16] & (1 << s):
                    assert primero is None
                    primero = h
                if primero is not None:
                    sitios.append((h, x, w))
                if h < 25:
                    s = 2*s+x%2
                    w += x%2
                    x = (3*x+1)//2 if x%2 else x//2
            else:
                if primero is None:
                    continue
                opciones = []
                for h, x, w in sitios:
                    j, m = min((j, m) for m, j, b in inversas(x, w+2, h)
                               if m < n or b < 9 << h)
                    assert 0 < m < n and avanza(m, j)[0] == x and avanza(n, h) == (x, w)
                    opciones.append((j, h, m, x))
                j, h, m, y = opciones[0]
                k, g, b, z = min(opciones)
                assert (h, j, g, k) == esperadas.pop(s)
                cruce[j, k] += 1
                visitantes[k] += 1
                if j-k == 17 and not ejemplos:
                    ejemplos.append((n, h, j, m, y, g, k, b, z))
                if k > 25:
                    assert r == 578671 and 9*m == 8*n+7 and j == h+3
        assert not esperadas
    assert not padres
    for fila in map(json.loads, (ruta/'cruce_reloj_minimo_20261215.jsonl').read_text().splitlines()):
        i = fila['indice']
        assert fila['total'] == sum(cruce.values())
        assert fila['formula'] == fila['ambas'] == sum(c for (a, _), c in cruce.items() if a <= i)
        assert fila['copa'] == sum(c for (_, b), c in cruce.items() if b <= i)
    print('Menor reloj y número de clases', sorted(visitantes.items()))
    print('Ejemplo de ahorro máximo', ejemplos)
    print('OK. Coinciden las dos fechas y los dos mínimos en', sum(cruce.values()), 'clases.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', type=Path, required=True)
    parser.add_argument('--pendientes', type=Path, required=True)
    args = parser.parse_args()
    verificar(args.ruta, args.pendientes)
