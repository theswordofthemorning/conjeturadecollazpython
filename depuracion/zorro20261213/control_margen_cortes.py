"""Márgenes separados de los dos retornos antes de uno."""
from argparse import ArgumentParser
import json
from pathlib import Path
import sqlite3

from control_bandas_fase3 import punto

AQUI = Path(__file__).resolve().parent


def cortes():
    cifras = {}
    for l in (AQUI/'evidencia_retorno_estrecho.txt').read_text(encoding='utf-8').splitlines():
        if l.startswith('Reloj, largo, cifras del cupo, margen, dos costes 1 '):
            c, b, m = map(int, l.split()[-5:-2])
            assert m == 23735*c//100000-b
            if c >= 125743:
                cifras[c] = m
    assert cifras == {125743: 14, 126797: 13}
    return max(cifras), max(cifras.values())


def evaluar(base):
    largo, ancho = cortes()
    with sqlite3.connect(base.resolve().as_uri()+'?mode=ro', uri=True) as db:
        datos = db.execute("""SELECT resto,copa FROM fase3clases WHERE serie='abc_alcance_retorno'
                              AND indice=65536 AND plazo=65536""")
        anterior = {int(l): c for l, c in datos}
    assert len(anterior) == 2189
    assert all(v == (23735*l//100000+32 <= 65536) for l, v in anterior.items())
    primero = min(l for l in anterior if not anterior[l])
    assert primero == 275985
    xs = set(range(primero, 276101)) | set(range(277000, 1000001, 1000))
    xs.update(k*largo+i for k in range(3, 8) for i in (0, 1))
    xs = sorted(xs)
    print('Votos previos, primer hueco y nuevas longitudes', len(anterior), primero, len(xs))
    for indice in (65536, 237300, 237372, 237375, 237400):
        for k in range(8):
            ys = []
            for l in xs:
                t = min(k, (l-1)//largo)
                p = 23735*l//100000
                assert (l+21).bit_length() <= p+16-ancho*t
                limite = 65536 if indice == 65536 else indice*l//1000000
                base2 = p+16-ancho*t
                f = base2+(25782*4**t-1).bit_length() <= limite
                c = base2+(25782*3**t-1).bit_length() <= limite
                assert not f or c
                ys.append(int(f)+2*int(c))
            quedan = [l for l, v in zip(xs, ys) if not v]
            print('Índice, rondas, N, F, unión, quedan, extremos', indice, k, len(xs), ys.count(3),
                  len(xs)-len(quedan), len(quedan), quedan[0] if quedan else '-', quedan[-1] if quedan else '-')
            yield punto('abc_margen_cortes', indice, k, xs, ys)


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    lector.add_argument('--salida', type=Path)
    args = lector.parse_args()
    datos = list(evaluar(args.base))
    if args.salida:
        args.salida.write_text(''.join(json.dumps(x, separators=(',', ':'))+'\n' for x in datos),
                               encoding='utf-8')
