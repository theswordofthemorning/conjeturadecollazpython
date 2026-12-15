"""Segundo control con suma de las ramas por multiplicidad binomial."""
from argparse import ArgumentParser
from functools import lru_cache
import json
from math import comb
from pathlib import Path
import sqlite3

AQUI = Path(__file__).resolve().parent


@lru_cache(None)
def masa(t, separa):
    # 2^14 veces el factor de cada rama. La corta conserva uno y la larga dos.
    corto, largo = 23735*125743//100000-29831, 23735*126797//100000-30082
    assert (corto, largo) == (14, 13)
    a = 1 << (14-(corto if separa else largo))
    b = 1 << (14-largo)
    return sum(comb(t, j)*a**j*b**(t-j) for j in range(t+1))


def sirve(l, k, indice, separa):
    resto = l
    pasos = 0
    while resto > 126797 and pasos < k:
        resto -= 126797
        pasos += 1
    umbral = 65536 if indice == 65536 else (l*indice)//1000000
    d = umbral+14*pasos-16-(l*23735)//100000
    return d >= 0 and masa(pasos, separa)*25782 <= 1 << d


def revisar(datos):
    conjuntos = {}
    for indice, k, l, codigo in datos:
        vistos = conjuntos.setdefault((indice, k), set())
        assert l not in vistos
        vistos.add(l)
        a = sirve(l, k, indice, False)
        b = sirve(l, k, indice, True)
        assert a+2*b == codigo
    xs = set(range(275985, 276101))
    xs.update(l*1000 for l in range(277, 1001))
    for k in range(3, 8):
        xs.update((k*126797, k*126797+1))
    assert len(conjuntos) == 40 and all(t == xs for t in conjuntos.values())
    assert not sirve(276095, 2, 65536, True) and sirve(276094, 2, 65536, True)
    assert 23735*275985*10+6*1000000 < 237372*275985
    print('Puntos y votos de márgenes', len(conjuntos), sum(map(len, conjuntos.values())))


def leer_lote():
    for linea in (AQUI/'margen_cortes_20261214.jsonl').read_text(encoding='utf-8').splitlines():
        fila = json.loads(linea)
        for codigo, grupo in enumerate(('ninguna', 'formula', 'copa', 'ambas')):
            for l in fila[grupo]:
                yield fila['indice'], fila['plazo'], l, codigo


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--lote', action='store_true')
    args = lector.parse_args()
    if args.lote:
        revisar(leer_lote())
    else:
        with sqlite3.connect(args.base.resolve().as_uri()+'?mode=ro', uri=True) as db:
            revisar(db.execute("""SELECT indice, plazo, CAST(resto AS INTEGER), formula+2*copa
                                  FROM fase3clases WHERE serie='abc_margen_cortes'"""))
