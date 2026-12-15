"""Coteja las clases, los conteos SQL, las precisiones y los bordes."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import sqlite3
from tempfile import TemporaryDirectory
import subprocess
import sys

from arbol_fase3 import ARBOLES, MARGENES
from abcd import LONGITUDES
from control_abcd import (BANDAS, PONDERADAS, verificar_banda, verificar_cruces,
                          verificar_elevaciones,
                          verificar_prefijo, verificar_transferencia, verificar_arbol)
from variaciones import preparar_variaciones, desglosar, leer_precision, leer_conteo, PUNTO

CARPETA = Path(__file__).resolve().parent
RAIZ = CARPETA.parents[1]


def precision_independiente(datos, bits, reglas):
    # Con los bits al revés cada prefijo forma un intervalo. Si contiene
    # dos respuestas distintas, alguna pareja contigua cambia de respuesta.
    orden = sorted((format(int(r[0]), f'0{bits}b')[::-1], int(r[0]),
                    any(r[j] for j in reglas)) for r in datos)
    return max(((d & -d).bit_length()
                for (_, x, a), (_, y, b) in zip(orden, orden[1:])
                if a != b for d in [x ^ y]), default=0)


def verificar_intervalo(db, v):
    a = 276214
    votos = []
    for origen, n, texto in db.execute("""SELECT primero,total,codigos FROM fase3longitudes
            WHERE serie=? AND fecha=? AND indice=? AND plazo=? ORDER BY primero""",
            tuple(v[c] for c in PUNTO)):
        assert origen == a and len(texto) == n
        a += n
        votos.append(texto)
    datos = ''.join(votos)
    assert a == 752345 and len(datos) == v['total'] and set(datos) <= set('0123')
    assert datos.count('0') == v['huecos'] and datos.count('2') == v['ganancia']
    assert datos.count('3') == v['ambas'] and datos.count('1')+datos.count('3') == v['formula']
    assert datos.count('2')+datos.count('3') == v['copa']
    for campo, positivos in [('bits_formula', '13'), ('bits_copa', '23'), ('bits_union', '123')]:
        z = datos.translate(str.maketrans({c: str(int(c in positivos)) for c in '0123'}))
        d = v[campo]
        assert 0 <= d <= v['bits'] and z == (z[:1 << d]*((len(z) >> d)+1))[:len(z)]
        if d:
            m = 1 << (d-1)
            assert z != (z[:m]*(len(z)//m+1))[:len(z)]


def verificar_cortes(db):
    sql = """SELECT resto FROM fase3clases
             WHERE serie=? AND fecha='2026-12-13' AND indice=16 AND plazo=?
             AND formula+copa>0"""
    padres = {39423, 52223, 59135}
    heredadas = set()
    for h, total, perdidas in [(16, 3, set()), (17, 234, {52223, 59135, 104959}),
                               (18, 868, {34815, 39423, 248831, 255743})]:
        dos, ambas = ({int(r[0]) for r in db.execute(sql, (s, h))}
                      for s in ('raton_dos', 'raton_dos_uno'))
        assert dos <= ambas and len(ambas) == total
        assert heredadas <= ambas and heredadas - dos == perdidas
        assert {r for r in ambas if r < 65536
                and all(t in ambas for t in range(r, 1 << h, 65536))} == padres
        heredadas = ambas | {r + (1 << h) for r in ambas}


def verificar_precision(db):
    # A J=9 las nueve capas se pueden ponderar exactamente en cada corte.
    sql = """SELECT bits, ternarias, total, descenso, seleccion, solo_binaria,
                    solo_ternaria, ambas, indecisas FROM fase3precision
             WHERE serie=? AND fecha='2026-12-13'"""
    for serie in ('orden_6', 'orden_7'):
        puntos = db.execute(sql, (serie,)).fetchall()
        assert len(puntos) == 96
        for h, j, n, d, seleccion, dos, tres, ambas, u in puntos:
            assert u == dos+tres+ambas and ambas == 2
            if j == 9 and h <= 13:
                capas = db.execute("""SELECT indice,total,formula FROM fase3variaciones
                        WHERE serie=? AND fecha='2026-12-13' AND plazo=?""", (serie,h)).fetchall()
                assert len(capas) == 9
                for campo, cuenta in [(1,n), (2,d)]:
                    assert sum((1 if c[0] == 9 else 2*3**(8-c[0]))*c[campo] for c in capas) == cuenta
    rejilla = db.execute("""SELECT bits,ternarias,sum(total),sum(indecisas)
        FROM fase3precision WHERE serie IN ('orden_6','orden_7') AND fecha='2026-12-13'
        GROUP BY bits,ternarias""").fetchall()
    assert len(rejilla) == 96
    for h, j, total, u in rejilla:
        assert total == 2**(h-7)*3**j and u == 10*3**(j-7)+3*2**(h-8)
    print('OK: 96 pares de profundidades y cruce con las capas de valoración.')


def verificar_doble(db):
    rejilla = db.execute("""SELECT bits, ternarias, sum(total), sum(indecisas), sum(ambas)
        FROM fase3precision WHERE serie IN ('doble_6','doble_7','doble_11')
        AND fecha='2026-12-13' GROUP BY bits, ternarias""").fetchall()
    assert len(rejilla) == 35
    masas = {}
    for h, j, total, u, ambas in rejilla:
        assert total == 49*2**(h-11)*3**(j-1) and ambas == 24
        assert u == 868*3**(j-11)+49*2**(h-10)+6
        masas[h, j] = Fraction(u, total)
    for h in range(14, 20):
        for j in range(13, 17):
            mixta = masas[h, j]-masas[h+1, j]-masas[h, j+1]+masas[h+1, j+1]
            assert mixta == Fraction(2, 49*2**(h-11)*3**(j-1))
    # F sólo depende de la capa y de los bits. A k>=10 todas las capas coinciden.
    for serie, h, j, n, d in db.execute("""SELECT serie,bits,ternarias,total,descenso
            FROM fase3precision WHERE serie IN ('doble_6','doble_7','doble_11')
            AND fecha='2026-12-13' AND bits<=15"""):
        capas = db.execute("""SELECT indice,total,formula FROM fase3variaciones
                WHERE serie=? AND fecha='2026-12-13' AND plazo=?""", (serie,h)).fetchall()
        assert len(capas) == 10
        for campo, cuenta in [(1,n), (2,d)]:
            assert sum((3**(j-10) if c[0] == 10 else 2*3**(j-c[0]-1))*c[campo]
                       for c in capas) == cuenta
    puntos = db.execute("""SELECT indice,plazo,total,formula,copa,ambas FROM fase3variaciones
            WHERE serie='gatas_agrupadas' AND fecha='2026-12-13' ORDER BY indice""")
    assert [tuple(p) for p in puntos] == [
        (1,189,14,9,13,8), (2,262,50,18,26,0), (3,330,99,27,39,0), (4,403,264,54,78,0)]
    puntos = db.execute("""SELECT plazo,total,ambas FROM fase3variaciones
            WHERE serie='gatas_repartidas' AND fecha='2026-12-13' ORDER BY indice""")
    assert [tuple(p) for p in puntos] == [(189,1,1), (262,2,2), (330,3,3), (403,6,6)]
    print('OK: tres filas en 35 cortes, 24 diferencias mixtas y dos órdenes de Gatas.')


def verificar_hojas(db):
    consulta = """SELECT bits, ternarias, sum(total), sum(indecisas), sum(seleccion)
                  FROM fase3precision WHERE fecha='2026-12-13' AND serie LIKE ?
                  GROUP BY bits,ternarias"""
    valores = {}
    for serie, balance in [('hojas_todas', 0), ('hojas_extra', -2), ('hojas_corta', 0),
                           ('hojas_media', 2), ('doble_%', 4)]:
        datos = {(h, j): (n, u, s) for h, j, n, u, s in db.execute(consulta, (serie,))}
        assert len(datos) == 35
        for (h, j), (n, u, s) in datos.items():
            assert n == 49*2**(h-11)*3**(j-1)
            if valores:
                assert u+s <= valores[h, j][1]+valores[h, j][2]
            if h < 20 and j < 17:
                assert 6*u-3*datos[h+1, j][1]-2*datos[h, j+1][1]+datos[h+1, j+1][1] == 3*balance
            if serie == 'doble_%':
                assert u-valores[h, j][1] == 49*2**(h-12)+3-62*3**(j-11)
        valores = datos
    print('OK: inclusión y efecto de una cifra en las cinco marcas.')


def verificar_conteos(db):
    filas = db.execute("""SELECT indice, plazo, total, formula, copa, ambas, ganancia, huecos
        FROM fase3conteos WHERE serie='permutaciones' AND fecha='2026-12-13' ORDER BY indice""")
    datos = [tuple(r) for r in filas]
    assert len(datos) == 14
    for b, h, n, f, c, a, g, u in datos:
        assert h == 255+485*b and (g, u) == (c-a, n-f-c+a)
    assert datos[8] == (9, 4620, 260887834350, 226212207300, 260716084712,
                        226040457672, 34675627040, 10)
    assert [next(b for b, _, n, f, c, a, g, u in datos if (f<n, c<n, u>0)[i])
            for i in range(3)] == [4, 6, 9]
    cruce = db.execute("""SELECT indice, plazo, total, formula, copa, ambas, ganancia, huecos
        FROM fase3variaciones WHERE serie='empalmes' AND fecha='2026-12-13'
        AND plazo=255+485*indice ORDER BY indice""")
    assert [tuple(r) for r in cruce] == datos[:2]
    cajas = db.execute("""SELECT indice, formula, copa, ambas FROM fase3variaciones
        WHERE serie='cajas' AND fecha='2026-12-13' AND plazo=90 ORDER BY indice""")
    assert [tuple(r) for r in cajas] == [
        (s, 7, c, a) for s, (c, a) in enumerate([(1, 0)]*5+[(6, 2), (11, 5)]+[(15, 7)]*3, 1)]
    coste = db.execute("""SELECT indice, formula, copa, ambas FROM fase3variaciones
        WHERE serie='coste' AND fecha='2026-12-13' AND plazo=61 ORDER BY indice""")
    assert [tuple(r) for r in coste] == [(13,5,1,0), (17,5,2,0), (20,5,3,1), (29,5,4,2),
                                         (35,5,5,3), (53,5,6,4), (89,5,8,5)]
    print('OK: diez escalones, siete cotas, catorce conteos y dos cruces con clases físicas.')


def verificar_siete(db):
    filas = db.execute("""SELECT serie,indice,plazo,total,formula,copa,ambas,huecos
        FROM fase3conteos WHERE serie IN ('siete_16','siete_18') AND fecha='2026-12-14'""")
    datos = {(serie, c, h): (n, f, t, a, u) for serie, c, h, n, f, t, a, u in filas}
    assert len(datos) == 660
    for h in range(8, 173):
        a, b, c, d = [datos[s, k, h] for s in ['siete_16', 'siete_18'] for k in [20, 29]]
        assert a[0] == b[0] == c[0] == d[0] and a[1] == c[1] >= b[1] == d[1]
        assert a[2] <= b[2] <= d[2] and a[2] <= c[2] <= d[2]
        assert a[3] == b[3] == 0
        for n, f, t, i, u in [a, b, c, d]:
            assert u == n-f-t+i
    for cota, j, minimo in [(20,27,61), (29,16,53)]:
        for h in range(8, 173):
            H = h+j
            admisible = False
            for t in range(H-6, H-3):
                p = 1
                while 3**p < 2**t:
                    p += 1
                if H >= minimo and 8*3**p < 9*2**t:
                    admisible = True
                    cuenta = datos['siete_18', cota, h][3]
                    assert all(datos['siete_18', cota, i-j][3] == cuenta
                               for i in range(t+4, t+7) if i-j <= 172)
            assert bool(datos['siete_18', cota, h][3]) == admisible
    print('OK: 660 conteos con dos entradas, dos techos y ternas a reloj común.')


def verificar_picos(db):
    filas = db.execute("""SELECT indice, plazo, total, formula, copa, ambas, ganancia, huecos
        FROM fase3conteos WHERE serie='picos_vecinas' AND fecha='2026-12-14'""")
    datos = {(h, i): (n, f, c, a, g, u) for h, i, n, f, c, a, g, u in filas}
    assert len(datos) == 278
    for h, total, visita, pico in [(80, 6, 28, 73), (88, 46, 28, 54), (107, 6077, 66, 100)]:
        anteriores = (0, 0, 0)
        for i in range(h+1):
            n, f, c, a, g, u = datos[h, i]
            assert n == total and g == c-a and u == n-f-g
            assert all(x <= y for x, y in zip(anteriores, (f, c, a)))
            assert (f == n) == (i >= visita) and (c == n) == (i >= pico)
            anteriores = (f, c, a)
        assert anteriores == (n, n, n)
    assert datos[88, 16] == (46, 0, 24, 0, 24, 22)
    assert datos[107, 35] == (6077, 5921, 172, 86, 86, 70)
    print('OK: 278 cortes acumulados de visita y pico en tres plazos de fusión.')


def verificar(ruta):
    _, tablas = preparar_variaciones(CARPETA/'series.json', RAIZ)
    db = sqlite3.connect(ruta.resolve().as_uri() + '?mode=ro', uri=True)
    try:
        assert db.execute('PRAGMA foreign_key_check').fetchall() == []
        for tabla, (columnas, filas) in tablas.items():
            consulta = f"SELECT {','.join(columnas)} FROM {tabla} ORDER BY rowid"
            assert db.execute(consulta).fetchall() == filas, tabla
        db.row_factory = sqlite3.Row
        puntos = db.execute('SELECT * FROM fase3tablero').fetchall()
        for v in puntos:
            if v['serie'] in LONGITUDES:
                verificar_intervalo(db, v)
                continue
            if v["serie"] in ARBOLES:
                continue
            if v['serie'] in PONDERADAS:
                verificar_prefijo(db, v, precision_independiente)
                continue
            if v['serie'] in BANDAS:
                verificar_banda(db, v)
                continue
            datos = db.execute("""SELECT resto,formula,copa FROM fase3clases
                WHERE serie=? AND fecha=? AND indice=? AND plazo=?""",
                tuple(v[c] for c in PUNTO)).fetchall()
            assert len(datos) == v['total']
            assert sum(f for _, f, c in datos) == v['formula']
            assert sum(c for _, f, c in datos) == v['copa']
            assert sum(f*c for _, f, c in datos) == v['ambas']
            assert sum(c*(1-f) for _, f, c in datos) == v['ganancia']
            assert sum((1-c)*(1-f) for _, f, c in datos) == v['huecos']
            for campo, reglas in (('bits_formula', (1,)), ('bits_copa', (2,)),
                                   ('bits_union', (1, 2))):
                assert v[campo] == precision_independiente(datos, v['bits'], reglas)
        verificar_cruces(db)
        verificar_arbol(db,puntos)
        verificar_arbol(db,puntos,firmas=True)
        for serie in MARGENES:
            verificar_arbol(db,puntos,margen=serie)
        verificar_elevaciones(db)
        verificar_transferencia(db)
        verificar_cortes(db)
        verificar_precision(db)
        verificar_doble(db)
        verificar_hojas(db)
        verificar_conteos(db)
        verificar_siete(db)
        verificar_picos(db)
        for l in (6, 7):
            resultados = db.execute('''SELECT plazo,ganancia,huecos FROM fase3tablero
                WHERE serie=? AND fecha='2026-12-13' AND plazo BETWEEN 11 AND 15
                ORDER BY plazo''', (f'intercambio_{l}',))
            assert [tuple(r) for r in resultados] == [
                (11,0,1), (12,0,2), (13,1,3), (14,3,5), (15,7,9)]
        consulta = """SELECT indice,formula,copa,ambas,huecos FROM fase3tablero
            WHERE serie='tres_cimas' AND plazo=9 AND fecha='2026-12-13'
              AND indice IN (17,22,23,60) ORDER BY indice"""
        assert [tuple(r) for r in db.execute(consulta)] == [
            (17,6,6,4,0), (22,5,6,3,0), (23,4,6,3,1), (60,0,6,0,2)]
        assert db.execute("""SELECT resto FROM fase3clases WHERE serie='tres_cimas'
            AND fecha='2026-12-13' AND indice=23 AND plazo=9 AND formula+copa=0""").fetchone()[0] == '324'
        print(f"OK: {len(puntos)} variaciones, {len(tablas['fase3clases'][1])} observaciones de clases.")
    finally:
        db.close()


def bordes():
    base = dict(serie='prueba', fecha='2026-12-13', indice=0, plazo=1, bits=1, total=2,
                ninguna=[0], formula=[1], copa=[], ambas=[])
    for cambio in (dict(total=3), dict(copa=[1]), dict(ambas=[2]),
                   dict(ninguna=[-1]), dict(bits=True), dict(indice=0.5)):
        try:
            desglosar(base | cambio)
        except ValueError:
            continue
        raise AssertionError(cambio)
    punto = dict(serie='prueba', fecha='2026-12-13', bits=2, ternarias=1, total=1, descenso=1,
                 descartada=0, seleccion=0, solo_binaria=0, solo_ternaria=0, ambas=0)
    leer_precision(punto)
    for cambio in (dict(total=2), dict(ternarias=True), dict(bits=-1), dict(ambas=0.5),
                   dict(fecha='2026-13-13'), dict(total=2**63, descenso=2**63)):
        try:
            leer_precision(punto | cambio)
        except ValueError:
            continue
        raise AssertionError(cambio)
    punto = dict(serie='prueba', fecha='2026-12-13', indice=1, plazo=2, total=3,
                 formula=2, copa=2, ambas=1)
    leer_conteo(punto)
    for cambio in (dict(ambas=0), dict(ambas=3), dict(total=0), dict(plazo=False),
                   dict(fecha='2026-02-30'), dict(indice=-1), dict(total=2**63), dict(bits=1)):
        try:
            leer_conteo(punto | cambio)
        except ValueError:
            continue
        raise AssertionError(cambio)
    with TemporaryDirectory() as carpeta:
        lean = Path(carpeta)/'LimitesCajas.lean'
        tasa = Path(carpeta)/'TasaSiete.lean'
        siete = Path(carpeta)/'siete_20261214.jsonl'
        franjas = Path(carpeta)/'Franjas.lean'
        final = Path(carpeta)/'FinalDatos.lean'
        picos = Path(carpeta)/'picos_20261214.jsonl'
        visita = Path(carpeta)/'VisitaDatos.lean'
        margen = Path(carpeta)/'MargenDatos.lean'
        directas = Path(carpeta)/'DirectasDatos.lean'
        intermedio = Path(carpeta)/'IntermedioDatos.lean'
        for programa, nombre, opciones in [
                ('control_franjas.py', 'franjas', ['--salida', str(franjas)]),
                ('control_final.py', 'final', ['--salida', str(final)]),
                ('control_picos.py', 'picos', ['--hasta', '107', '--salida', str(picos)]),
                ('control_visita.py', 'visita', ['--salida', str(visita)]),
                ('control_cuatro.py', 'cuatro', ['--hasta', '145']),
                ('control_margen.py', 'margen', ['--salida', str(margen)]),
                ('control_aproximacion.py', 'aproximacion', ['--vueltas', '11']),
                ('control_presupuesto.py', 'presupuesto', ['--pasos', '64']),
                ('control_fusion.py', 'fusion', ['--pasos', '64']),
                ('control_uno.py', 'uno', ['--vueltas', '22']),
                ('control_marcas.py', 'marcas', ['--valoracion', '13']),
                ('control_treinta.py', 'treinta', ['--hasta', '12']),
                ('control_fuera.py', 'fuera', ['--hasta', '64']),
                ('control_descenso_marcas.py', 'descenso_marcas', ['--hasta', '256']),
                ('control_dos_descensos.py', 'dos_descensos', ['--hasta', '256']),
                ('control_empates.py', 'empates', ['--hasta', '17', '--contraste', '10']),
                ('control_logaritmo.py', 'logaritmo',
                 ['--hasta', '17', '--extra', '4', '--contraste', '9']),
                ('control_potencias.py', 'potencias',
                 ['--k', '60', '--contraste', '37', '--bits', '12']),
                ('control_defecto.py', 'defecto', ['--hasta', '10']),
                ('control_progresion.py', 'progresion', ['--hasta', '33']),
                ('control_margen_peso.py', 'margen_peso', ['--peso', '36', '--bits', '24']),
                ('control_margen_peso.py', 'margen_38', ['--peso', '38', '--bits', '24']),
                ('control_peso_potencias.py', 'peso_breve',
                 ['--peso', '30', '--salida', str(Path(carpeta)/'PesosDatos.lean')]),
                ('control_directas_peso.py', 'directas_peso',
                 ['--peso', '36', '--salida', str(directas)]),
                ('control_intermedio_peso.py', 'intermedio_peso',
                 ['--salida', str(intermedio)]),
                ('control_cruce.py', 'cruce', ['--pasos', '12', '--contraste', '7']),
                ('control_reserva.py', 'reserva_breve',
                 ['--hasta', '300000', '--contraste', '8192']),
                ('certificar_cajas.py', 'limites_cajas', ['--salida', str(lean)]),
                ('control_bordes.py', 'bordes', []),
                ('control_colas.py', 'colas', ['--hasta', '24']),
                ('control_umbral.py', 'umbral', ['--hasta', '172', '--salida', str(siete)]),
                ('control_altura.py', 'altura', ['--hasta', '220', '--tabla', str(siete)]),
                ('control_tasa_siete.py', 'tasa_siete', ['--salida', str(tasa)])]:
            resultado = subprocess.run([sys.executable, '-B', str(CARPETA/programa), *opciones],
                                       check=True, stdout=subprocess.PIPE, encoding='utf-8')
            assert resultado.stdout == (CARPETA/f'evidencia_{nombre}.txt').read_text(encoding='utf-8')
        for producto in (lean, tasa, siete, franjas, final, picos, visita, margen, directas, intermedio):
            assert producto.read_bytes() == (CARPETA/producto.name).read_bytes()
        doble = Path(carpeta)/'doble_20261213.jsonl'
        for nombre, programa, opciones in [
                ('observaciones', 'capturar_20261213.py', []),
                ('cortes', 'control_cortes.py', ['--hasta', '18']),
                ('intercambios', 'control_intercambios.py', ['--hasta', '15', '--valoracion', '128']),
                ('orden', 'control_orden.py', ['--hasta', '13', '--maximo', '64']),
                ('hojas', 'control_hojas.py', ['--profundidad', '3', '--bits', '20', '--ternarias', '17']),
                ('vigentes', 'control_vigentes.py', ['--hasta', '4']),
                ('cajas', 'control_cajas.py', ['--escalones', '10']),
                ('coste', 'control_coste.py', ['--bucles', '32']),
                ('empalmes', 'control_empalmes.py', ['--hasta', '2']),
                ('permutaciones', 'control_permutaciones.py', ['--hasta', '14']),
                ('ruptura', 'control_ruptura.py', ['--hasta', '15', '--bits', '20',
                                                   '--ternarias', '17', '--precision', str(doble)]),
                ('precision', 'control_precision.py', ['--bits', '22', '--ternarias', '16'])]:
            lote = Path(carpeta)/f'{nombre}_20261213.jsonl'
            resultado = subprocess.run([sys.executable, '-B', str(CARPETA/programa),
                                        *opciones, '--salida', str(lote)],
                                       check=True, stdout=subprocess.PIPE, encoding='utf-8')
            assert lote.read_text(encoding='utf-8') == (CARPETA/lote.name).read_text(encoding='utf-8')
            if nombre != 'observaciones':
                assert resultado.stdout == (CARPETA/f'evidencia_{nombre}.txt').read_text(encoding='utf-8')
        assert doble.read_bytes() == (CARPETA/doble.name).read_bytes()
    print('OK: lotes reproducidos y datos inválidos rechazados.')


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--base', type=Path, default=RAIZ/'afirmaciones.db')
    parser.add_argument('--solo-base', action='store_true', help='cotejar lotes y SQL sin repetir experimentos')
    args = parser.parse_args()
    verificar(args.base)
    if not args.solo_base:
        bordes()
