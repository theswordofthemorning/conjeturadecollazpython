"""Mantener 9m=8n+7 en todos los padres compatibles, sin exigir unicidad."""
from argparse import ArgumentParser
from collections import Counter
import json
from pathlib import Path

from control_copa_radios import contar
from verificar_bloques import avanza
from verificar_copa_radios import reunir


def revisar(ruta):
    estadistica = Counter()
    casos = []
    for r, x, w, _ in map(json.loads, (ruta/'desplazados_20261215.jsonl').read_text().splitlines()):
        if r%9 != 7:
            continue
        m = (8*r+7)//9
        assert 0 < m < r and avanza(r, 16) == (x, w) and avanza(m, 3) == (3*r+5, 3)
        y, p = avanza(m, 19)
        g = p-w-2
        d = y-3**g*x if g > 0 else x-3**(-g)*y if g < 0 else abs(x-y)
        L = next(i for i in range(23) if contar(abs(g), d, i))
        if L:
            assert reunir(x, y, 3**(w+2), 3**p, L-1) == 0
        k = reunir(x, y, 3**(w+2), 3**p, L)
        assert k == contar(abs(g), d, L) > 0
        estadistica[L] += 1
        if L == 22:
            casos.append((r, g, d, k))
    assert sum(estadistica.values()) == 1360
    print('Primer plazo desde el corte 16 y número de padres', sorted(estadistica.items()))
    print('Extremos en 22, padre, diferencia de pesos ajustada, término y clases', casos)


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', required=True, type=Path)
    revisar(parser.parse_args().ruta)
