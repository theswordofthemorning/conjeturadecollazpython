"""Busca cruces de la fórmula y la copa en afirmaciones.db, sin modificarla."""
import argparse
from fractions import Fraction
from pathlib import Path
import sqlite3

import arbol_fase3 as arbol
from abcd import BANDAS, LONGITUDES, PONDERADAS, tabla_ponderada


def bloques(db, punto, resto):
    serie, fecha, h, k = punto
    if serie in LONGITUDES:
        sql = """SELECT primero,codigos FROM fase3longitudes
                 WHERE serie=? AND fecha=? AND indice=? AND plazo=?"""
        valores = list(punto)
        if resto is not None:
            sql += ' AND primero<=? AND ?<primero+total'
            valores.extend((resto, resto))
        for inicio, datos in db.execute(sql+' ORDER BY primero', valores):
            for i in (range(len(datos)) if resto is None else (resto-inicio,)):
                v = int(datos[i])
                yield inicio+i, v % 2, v//2
        return
    f, c = BANDAS[serie]
    sql = """SELECT a.primero,a.codigos,b.codigos
        FROM fase3bandas a JOIN fase3bandas b USING(fecha,indice,primero)
        WHERE a.fecha=? AND a.indice=? AND a.plazo=? AND b.plazo=?"""
    valores = [fecha, h, k, h if serie == 'abc_herencia' else k]
    if resto is not None:
        if not 2**h <= resto < 2**(h+1) or resto % 12 != 8:
            return
        sql += ' AND a.primero<=? AND ?<a.primero+12*a.total'
        valores.extend([resto, resto])
    for origen, a, b in db.execute(sql+' ORDER BY a.primero', valores):
        indices = range(len(a)) if resto is None else [(resto-origen)//12]
        for i in indices:
            yield origen+12*i, int(bool((ord(a[i])-65) & f)), int(bool((ord(b[i])-65) & c))


def prefijos(db, punto, resto):
    serie, fecha, h, k = punto
    f, c = PONDERADAS[serie]
    tabla = tabla_ponderada(serie)
    sql = f"""SELECT resto,{f}<=?,{c}<=?,cantidad FROM {tabla}
        WHERE fecha=? AND indice=?"""
    valores = [k,k,fecha,h]
    if resto is not None:
        sql += ' AND resto=?'
        valores.append(str(resto))
    return db.execute(sql+' ORDER BY length(resto),resto', valores)


def grupos(nodos,serie,plazo,resto):
    f,c = arbol.ARBOLES[serie]
    datos = (arbol.hojas(nodos,margenes=serie in arbol.MARGENES) if resto is None
             else arbol.buscar(nodos,resto))
    for r,n,fila in datos:
        yield r,int(fila[f]<=plazo),int(fila[c]<=plazo),n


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
        if args.abcd:
            consulta = 'SELECT * FROM fase3abcd'
            if filtros:
                consulta += ' WHERE ' + ' AND '.join(filtros)
            datos = db.execute(consulta+' ORDER BY serie,fecha,indice,plazo', valores)
            print(*(c[0] for c in datos.description), sep=' | ')
            for fila in datos:
                print(*fila, sep=' | ')
            return
        if args.supera_uno:
            filtros.append('formula>total-copa')
        if args.huecos:
            filtros.append('huecos>0')
        if args.resto is not None:
            especiales = list(BANDAS)+sorted(LONGITUDES)+list(PONDERADAS)+list(arbol.ARBOLES)
            marcas = ','.join('?' for _ in especiales)
            valores.extend(especiales)
            filtros.append(f"""(serie IN ({marcas}) OR EXISTS (SELECT 1 FROM fase3clases c WHERE
                (c.serie,c.fecha,c.indice,c.plazo)=(v.serie,v.fecha,v.indice,v.plazo)
                AND c.resto=? AND c.formula+c.copa=0))""")
            valores.append(str(args.resto))
        consulta = 'SELECT * FROM fase3conteos v' if args.conteos else 'SELECT * FROM fase3tablero v'
        if filtros:
            consulta += ' WHERE ' + ' AND '.join(filtros)
        consulta += ' ORDER BY serie,fecha,indice,plazo'
        db.row_factory = sqlite3.Row
        encabezado = 'serie | fecha | índice | plazo | total | F | C | suma | ambas | ganancia | huecos'
        print(encabezado if args.conteos else encabezado+' | bits F/C/unión')
        guardada = None
        for fila in db.execute(consulta, valores):
            total = fila['total']
            f, c = Fraction(fila['formula'], total), Fraction(fila['copa'], total)
            punto = tuple(fila[k] for k in ('serie','fecha','indice','plazo'))
            if punto[0] in arbol.ARBOLES and (args.resto is not None or args.detalle):
                clave = (*punto[1:3],punto[0])
                if guardada!=clave:
                    guardada = clave
                    nodos = arbol.leer(db,*punto[1:3],firmas=punto[0] not in arbol.ESCALA)
                    if punto[0] in arbol.MARGENES:
                        nodos = arbol.margenes.proyectar(nodos,punto[0])
                if args.resto is not None and not any(a+b==0 for _,a,b,_ in
                        grupos(nodos,punto[0],punto[3],args.resto)):
                    continue
            if args.resto is not None and (punto[0] in BANDAS or punto[0] in LONGITUDES):
                if not any(a+b == 0 for _, a, b in bloques(db, punto, args.resto)):
                    continue
            if args.resto is not None and punto[0] in PONDERADAS:
                if not any(a+b == 0 for _,a,b,_ in prefijos(db, punto, args.resto)):
                    continue
            bits = [] if args.conteos else [
                '/'.join(str(fila[k]) for k in ('bits_formula','bits_copa','bits_union'))]
            print(*punto, total, f, c, f+c, fila['ambas'], fila['ganancia'], fila['huecos'], *bits, sep=' | ')
            if args.detalle:
                if punto[0] in arbol.ARBOLES:
                    for r,a,b,n in grupos(nodos,punto[0],punto[3],args.resto):
                        marca = ('pendiente','sólo F','sólo C','ambas')[a+2*b]
                        unidad = 'clases agrupadas, un testigo' if args.resto is None else 'continuaciones'
                        print(f'    {r}  {marca}  ({n} {unidad})')
                    continue
                if punto[0] in PONDERADAS:
                    for r,a,b,n in prefijos(db,punto,args.resto):
                        marca = ('pendiente', 'sólo F', 'sólo C', 'ambas')[a+2*b]
                        unidad = 'continuación' if n==1 else 'continuaciones'
                        print(f'    {r}  {marca}  ({n} {unidad})')
                    continue
                datos = bloques(db, punto, args.resto) if punto[0] in BANDAS or punto[0] in LONGITUDES else db.execute(
                    """SELECT resto,formula,copa FROM fase3clases
                    WHERE serie=? AND fecha=? AND indice=? AND plazo=?
                    ORDER BY length(resto),resto""", punto)
                for r, a, b in datos:
                    if args.resto is not None and int(r) != args.resto:
                        continue
                    print(f"    {r}  " + ('pendiente', 'sólo F', 'sólo C', 'ambas')[a+2*b])
    finally:
        db.close()


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--base', type=Path, default=Path(__file__).resolve().parents[2]/'afirmaciones.db')
    parser.add_argument('--abcd', action='store_true', help='comparar cada plazo con el inicial')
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
    if opciones.abcd and (opciones.series or opciones.conteos or opciones.precision or opciones.detalle
                          or opciones.resto is not None or opciones.supera_uno or opciones.huecos):
        parser.error('--abcd admite --serie, --fecha, --indice y --plazo')
    if opciones.conteos and (opciones.series or opciones.precision or opciones.detalle
                             or opciones.resto is not None):
        parser.error('--conteos admite --serie, --fecha, --indice, --plazo, --huecos y --supera-uno')
    if opciones.ternarias is not None and not opciones.precision:
        parser.error('--ternarias requiere --precision')
    if opciones.precision and (opciones.series or opciones.indice is not None or opciones.supera_uno
                               or opciones.huecos or opciones.resto is not None or opciones.detalle):
        parser.error('--precision admite --serie, --fecha, --plazo y --ternarias')
    consultar(opciones)
