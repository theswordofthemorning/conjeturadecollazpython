"""Vuelve a obtener el primer lote de observaciones de los cálculos exactos."""
import argparse
from itertools import product
import json
from pathlib import Path

from control_reinicios import CORTO, LARGO, FINAL, componer, fisico
from control_salidas import afin
from tablero import contrastar


def fila(serie, parametro, plazo, datos):
    grupos = {'ninguna': [], 'formula': [], 'copa': [], 'ambas': []}
    for resto, (f, c) in sorted(datos.items()):
        grupos[list(grupos)[int(f)+2*int(c)]].append(resto)
    return dict(serie=serie, fecha='2026-12-13', indice=parametro, plazo=plazo,
                bits=plazo, total=len(datos), **grupos)


def observaciones():
    for k in range(1, 37):
        bajas = {(9**k*r-5) % 32: afin(k, r) <= 5 for r in range(1, 32, 2)}
        for serie, restos in [('quinta_impar', {16}), ('quinta_completa', {0, 16})]:
            yield fila(serie, k, 5, {r: (b, r in restos) for r, b in bajas.items()})
    for k, h in product((4, 6, *range(16, 25), 30, 60), (8, 9, 10, 12)):
        modulo = 2**h
        datos = {}
        for r in range(4, modulo, 64):
            u = ((r+5)*pow(9, -k, modulo)) % modulo
            datos[r] = contrastar(k, u, h, h == 9)
        padres = {r: (f, c and datos[r ^ (modulo//2)][1]) for r, (f, c) in datos.items()}
        yield fila('tres_cimas', k, h, padres)
    bloques = ([CORTO]*51, [LARGO]*2)
    casos = {}
    for a, b in product(bloques, repeat=2):
        r, h, s = componer(a+b+[FINAL])
        casos[r] = (3**s < 2**h, fisico(r, h)[7] == 2)
    yield fila('reinicios', 2, 262, casos)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--salida', required=True, type=Path)
    args = parser.parse_args()
    datos = ''.join(json.dumps(f, ensure_ascii=False, separators=(',', ':'))+'\n'
                    for f in observaciones())
    args.salida.write_text(datos, encoding='utf-8')
