"""Busca cruces de la fórmula y la copa en afirmaciones.db, sin modificarla."""
import argparse
from fractions import Fraction
from pathlib import Path
import sqlite3


def consultar_precision(db, args):
    filtros, valores = [], []
    for nombre, valor in [('serie', args.serie), ('fecha', args.fecha),
                          ('bits', args.plazo), ('ternarias', args.ternarias)]:
        if valor is not None:
            filtros.append(nombre+'=?')
            valores.append(valor)
    sql = """SELECT serie, fecha, bits, ternarias, total, descenso, descartada, seleccion,
                    solo_binaria, solo_ternaria, ambas, indecisas FROM fase3precision"""
    if filtros:
        sql += ' WHERE ' + ' AND '.join(filtros)
    print('serie | fecha | bits | ternarias | total | descenso | descartada | selección | '
          'falta 2 | falta 3 | faltan ambas | indecisas | fracción indecisa')
    for fila in db.execute(sql+' ORDER BY fecha,bits,ternarias,serie', valores):
        print(*fila, Fraction(fila[-1], fila[4]), sep=' | ')


def consultar(args):
    db = sqlite3.connect(args.base.resolve().as_uri() + '?mode=ro', uri=True)
    try:
        if args.precision:
            consultar_precision(db, args)
            return
        if args.series:
            for serie, familia, parametro, f, c in db.execute(
                    'SELECT serie,familia,parametro,formula,copa FROM fase3series ORDER BY serie'):
                print(serie, familia, parametro, f, c, sep=' | ')
            return
        filtros, valores = [], []
        for nombre in ('serie', 'fecha', 'indice', 'plazo'):
            valor = getattr(args, nombre)
            if valor is not None:
                filtros.append(nombre+'=?')
                valores.append(valor)
        if args.supera_uno:
            filtros.append('formula>total-copa')
        if args.huecos:
            filtros.append('huecos>0')
        if args.resto is not None:
            filtros.append("""EXISTS (SELECT 1 FROM fase3clases c WHERE
                (c.serie,c.fecha,c.indice,c.plazo)=(v.serie,v.fecha,v.indice,v.plazo)
                AND c.resto=? AND c.formula+c.copa=0)""")
            valores.append(str(args.resto))
        consulta = 'SELECT * FROM fase3conteos v' if args.conteos else 'SELECT * FROM fase3tablero v'
        if filtros:
            consulta += ' WHERE ' + ' AND '.join(filtros)
        consulta += ' ORDER BY serie,fecha,indice,plazo'
        db.row_factory = sqlite3.Row
        encabezado = 'serie | fecha | índice | plazo | total | F | C | suma | ambas | ganancia | huecos'
        print(encabezado if args.conteos else encabezado+' | bits F/C/unión')
        for fila in db.execute(consulta, valores):
            total = fila['total']
            f, c = Fraction(fila['formula'], total), Fraction(fila['copa'], total)
            punto = tuple(fila[k] for k in ('serie','fecha','indice','plazo'))
            bits = [] if args.conteos else [
                '/'.join(str(fila[k]) for k in ('bits_formula','bits_copa','bits_union'))]
            print(*punto, total, f, c, f+c, fila['ambas'], fila['ganancia'], fila['huecos'], *bits, sep=' | ')
            if args.detalle:
                for r, a, b in db.execute("""SELECT resto,formula,copa FROM fase3clases
                    WHERE serie=? AND fecha=? AND indice=? AND plazo=?
                    ORDER BY length(resto),resto""", punto):
                    print(f"    {r}  " + ('pendiente', 'sólo F', 'sólo C', 'ambas')[a+2*b])
    finally:
        db.close()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base', type=Path, default=Path(__file__).resolve().parents[2]/'afirmaciones.db')
    parser.add_argument('--series', action='store_true', help='mostrar las definiciones')
    parser.add_argument('--serie')
    parser.add_argument('--fecha')
    parser.add_argument('--indice', type=int)
    parser.add_argument('--plazo', type=int)
    parser.add_argument('--supera-uno', action='store_true')
    parser.add_argument('--huecos', action='store_true')
    parser.add_argument('--resto', type=int, help='variaciones donde este resto figura pendiente')
    parser.add_argument('--detalle', action='store_true')
    parser.add_argument('--conteos', action='store_true', help='conteos exactos sin lista de restos')
    parser.add_argument('--precision', action='store_true',
                        help='cortes de dos bases, con --plazo para las cifras binarias')
    parser.add_argument('--ternarias', type=int, help='cifras de base tres en --precision')
    opciones = parser.parse_args()
    if opciones.conteos and (opciones.series or opciones.precision or opciones.detalle
                             or opciones.resto is not None):
        parser.error('--conteos admite --serie, --fecha, --indice, --plazo, --huecos y --supera-uno')
    if opciones.ternarias is not None and not opciones.precision:
        parser.error('--ternarias requiere --precision')
    if opciones.precision and (opciones.series or opciones.indice is not None or opciones.supera_uno
                               or opciones.huecos or opciones.resto is not None or opciones.detalle):
        parser.error('--precision admite --serie, --fecha, --plazo y --ternarias')
    consultar(opciones)
