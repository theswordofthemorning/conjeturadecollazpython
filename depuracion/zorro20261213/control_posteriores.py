"""Cruce entre enlaces ya en 25 y los de 26 a 30, con un voto por clase viva."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
import hashlib
import json
from pathlib import Path


def avanzar(fila, h):
    assert h > 0
    return {w: [x+y for x, y in zip(fila.get(w, [0]*3), fila.get(w-1, [0]*3))]
            for w in range(min(fila), max(fila)+2) if 3**w >= 2**(h+1)}


def resumen(datos):
    return [sum(x) for x in zip(*datos.values())]


def minimo(fila, h, izquierda, derecha):
    a = b = 0
    relaciones = []
    for w in sorted(fila):
        z = 271*w-171*h
        assert z > 0
        coef = z*171**(w-min(fila))*100**(max(fila)-w)
        a += coef*izquierda(*fila[w])
        b += coef*derecha(*fila[w])
        if a:
            relaciones.append((Fraction(b, a), w))
    return min(relaciones)


def cocientes(fila, h):
    def total(t, a, b):
        return t

    def antes(t, a, b):
        return a

    def despues(t, a, b):
        return b

    def gana(t, a, b):
        return b-a

    print('Corte', h, 'mínimo de cocientes de sumas parciales y último peso usado')
    for x, y in [(total, antes), (total, despues), (total, gana), (antes, gana)]:
        valor, w = minimo(fila, h, x, y)
        print(y.__name__, '/', x.__name__, valor, w, 'por diez mil', int(10000*valor))


def validar(ruta, salida, archivo, segundo, padres):
    assert archivo.read_bytes() == segundo.read_bytes()
    print('Dos implementaciones coinciden. SHA-256', hashlib.sha256(archivo.read_bytes()).hexdigest())
    original = set(json.loads(padres.read_text()))
    assert len(original) == 6800
    filas = Counter()
    matriz = {}
    resumenes = {}
    pendientes = set(original)
    ultimo = None
    leidas = 0
    with archivo.open() as f:
        for linea in f:
            r, h, w, t, a, b, n, c = map(int, linea.split())
            assert (r, h, w) > (ultimo or (0, 0, 0))
            if ultimo is None or r != ultimo[0]:
                assert h == 16 and t == 1 and 0 < r < 589824
                pendientes.remove(r)
                previo = {}
            ultimo = r, h, w
            assert 16 <= h <= 30 and 3**w >= 2**h and w <= h
            assert 0 <= a <= b <= t and 0 <= n <= b and c == 0
            v = [t, a, b, n, c]
            if h > 16:
                p = [sum(previo.get((h-1, i), (0, 0, 0))[j] for i in (w, w-1))
                     for j in range(3)]
                assert p[0] == t and p[2]+n == b
                assert (p[1] if h > 25 else b) == a
            previo[h, w] = v
            for j, x in enumerate(v):
                filas[h, w, j] += x
            leidas += 1
    assert not pendientes
    print('Filas contrastadas', leidas)
    antiguas = {x['indice']:x for x in map(json.loads,
                (ruta/'cruce_en_pie_20261215.jsonl').read_text().splitlines())}
    print('H vivas hasta25 hastaH primeras sóloCola ganancia')
    for h in range(16, 31):
        actual = {w: [filas[h, w, j] for j in range(5)] for w in range(1, h+1)
                  if filas[h, w, 0]}
        matriz[h] = actual
        t, a, b, n, c = resumen(actual)
        resumenes[h] = t, a, b, n, c
        if h in antiguas:
            x = antiguas[h]
            assert (x['total'], x['formula'], x['copa'], x['ambas']) == (t, b-n, b, b-n)
        print(h, t, a, b, n, c, b-a)
    with (salida/'pesos_posteriores_20261215.jsonl').open('w', encoding='utf8') as f:
        for h in range(25, 31):
            for w, v in matriz[h].items():
                print(json.dumps([h, w, *v], separators=(',', ':')), file=f)
    with (salida/'cruce_posteriores_20261215.jsonl').open('w', encoding='utf8') as f:
        for h in range(25, 31):
            t, a, b, _, _ = resumenes[h]
            print(json.dumps(dict(serie='enlaces_posteriores', fecha='2026-12-15',
                                  indice=h, plazo=25, total=t, formula=a, copa=b, ambas=a),
                             separators=(',', ':')), file=f)
    fila = {w:x[:3] for w, x in matriz[30].items()}
    for h in range(30, 33):
        print('Sólo se heredan enlaces de 25 y 30', h, *resumen(fila))
        cocientes(fila, h)
        fila = avanzar(fila, h)


if __name__ == '__main__':
    parser = ArgumentParser()
    for opcion in ('ruta', 'salida', 'archivo', 'segundo', 'padres'):
        parser.add_argument('--'+opcion, type=Path, required=True)
    validar(**vars(parser.parse_args()))
