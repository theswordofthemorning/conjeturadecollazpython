"""Lee el catálogo incluido en el mapa Complex sin reconstruir ni alterar el laboratorio.

Sin argumentos comprueba las dos copias del mapa (tarjetas y tabla).
--sqlite coteja el fichero local en modo inmutable. La consulta normal no lo necesita.
--id 2795 2798 2816 muestra los textos originales.
--buscar 'dos relojes|relevos' busca también en notas y correcciones.
"""
import argparse
import base64
from collections import Counter
import gzip
import json
from pathlib import Path
import re
import sqlite3
import unicodedata

REPO = Path(__file__).resolve().parents[3]
MAPA = REPO / 'depuracion/mapa20261011/MapaDependenciasComplex.html'


def catalogo():
    contenido = MAPA.read_text(encoding='utf-8')
    bloque = contenido.split('<script id="datos-mapa" type="application/json">', 1)[1]
    datos = json.loads(bloque.split('</script>', 1)[0])

    def filas(nombre):
        t = datos['tablas'][nombre]
        valores = json.loads(gzip.decompress(base64.b64decode(t['datos'], validate=True)))
        return [dict(zip(t['columnas'], f, strict=True)) for f in valores]

    af = filas('afirmaciones')
    a = {d['id']: d for d in af}
    assert len(a) == len(af) == len(datos['afirmaciones'])
    assert set(a) == {d['id'] for d in datos['afirmaciones']}
    for d in datos['afirmaciones']:
        assert all(v == d[k] for k, v in a[d['id']].items())
    assert Counter(r['estado'] for r in af) == Counter(datos['conteo'])
    c = filas('correcciones')
    assert len(c) == len(datos['correcciones'])
    return datos['version'], a, {d['id']: d for d in c}, len(filas('fase4tandas'))


def contrasta(a, c):
    ruta = (REPO / 'afirmaciones.db').as_uri() + '?mode=ro&immutable=1'
    with sqlite3.connect(ruta, uri=True) as db:
        db.execute('PRAGMA query_only=ON')
        db.row_factory = sqlite3.Row
        for tabla, datos in [('afirmaciones', a), ('correcciones', c)]:
            origen = {r['id']: dict(r) for r in db.execute('SELECT * FROM ' + tabla)}
            ambos = origen.keys() & datos.keys()
            print(tabla, 'en SQLite', len(origen), 'idénticas', sum(origen[i] == datos[i] for i in ambos),
                  'sólo en mapa', len(datos.keys()-ambos), 'sólo en SQLite', len(origen.keys()-ambos))
            print('Diferencias de contenido', sorted(i for i in ambos if origen[i] != datos[i]))


def normaliza(s):
    return ''.join(c for c in unicodedata.normalize('NFKD', s.lower()) if not unicodedata.combining(c))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sqlite', action='store_true')
    p.add_argument('--id', type=int, nargs='+')
    p.add_argument('--buscar', metavar='PATRÓN')
    args = p.parse_args()
    v, a, c, f = catalogo()
    print('Complex', v, 'afirmaciones', len(a), 'correcciones', len(c), 'tandas F4', f)
    print('Estados según el registro', dict(sorted(Counter(d['estado'] for d in a.values()).items())))
    print('Tarjetas y tabla coinciden en las siete columnas de afirmaciones')
    if args.sqlite:
        contrasta(a, c)
    if args.id:
        for i in args.id:
            print(json.dumps(a[i], ensure_ascii=False))
    if args.buscar:
        patron = re.compile(normaliza(args.buscar))
        for prefijo, registros in [('A', a), ('C', c)]:
            for i, d in sorted(registros.items()):
                if patron.search(normaliza(' '.join(str(x) for x in d.values()))):
                    print(prefijo + str(i), d.get('estado', 'corrección'), d.get('fichero', ''),
                          d.get('enunciado', d.get('leccion')))


if __name__ == '__main__':
    main()
