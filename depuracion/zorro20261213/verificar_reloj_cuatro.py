"""Contraste independiente de los dos calendarios de Gatas y Ratón en SQLite."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import re
import sqlite3

AQUI = Path(__file__).resolve().parent
SERIES = ('abc_reloj_cuatro', 'abc_simultaneas', 'abc_coste_empate', 'abc_calendario_uno')


def ventanas():
    # Las fracciones se leen de Lean. No se usan las rutas, los códigos
    # de grupo ni la aritmética de intervalos del generador de Fase 3.
    texto = (AQUI/'CostesSimultaneos.lean').read_text(encoding='utf-8')
    uno = []
    for d, a in re.findall(r'uno (\d+) (\d+)', texto):
        b, c = 1 << (int(d)-4), 3**int(a)
        uno.append((int(d), b, c, 17*b, 16*c))
    patron = r'tramo (\d+) (\d+) (\d+) (\d+) (\d+)'
    empate = [tuple(map(int, f)) for f in re.findall(patron, texto)]
    assert len(uno) == 11 and len(empate) == 12
    return uno, empate


def predicciones(hasta):
    uno, empate = ventanas()
    datos = {}
    for i in range(22, hasta+1):
        x, y = 1, 1 << i
        while x <= y:
            x *= 3

        def minimo(tabla):
            return min((d for d, a, b, c, e in tabla if a*y < b*x and e*x < c*y), default=None)

        u = minimo(uno) if i >= 384 and 2*x < 3*y else None
        f = minimo(empate)
        estricto = 3*y < 2*x and 8192*x < 12393*y
        # Dentro de las fechas posibles del empate, (0,11,47) sólo se
        # pierde en la primera banda y en el inicio de la cuarta.
        marca = f is not None and 4096*x > 4131*y and (729*x < 1024*y or 512*x > 729*y)
        datos[i] = u, f, estricto, marca
    return datos


def historico(base,datos):
    for tabla, esperado in [('fase3ramas', 39258), ('fase3arbol', 3835)]:
        total = 0
        fechas = set()
        for h, i, uno, n in base.execute(f"""SELECT indice, cuatro, uno, COUNT(*)
                FROM {tabla} WHERE cuatro>0 GROUP BY indice,cuatro,uno"""):
            _, empate, antes, _ = datos[i]
            total += n
            assert uno >= i
            d = 41 if antes else empate
            assert antes == (i < uno) and d and h >= i+d, (h, i, uno, d)
            if antes and h == i+41:
                assert uno == i+18
            if h == i+d:
                fechas.add((i,h))
        assert total == esperado and len(fechas) == 14
        print('Contraste histórico', tabla, total, 'filas y', len(fechas), 'fechas en su plazo mínimo')


def verificar(base):
    datos = predicciones(4096)
    historico(base, datos)
    cuenta = Counter()
    aumentos = Counter(f-u for u, f, _, _ in datos.values() if u and f)
    assert aumentos == {19: 130, 27: 46, 38: 186, 46: 90, 57: 46, 65: 39}
    consulta = """SELECT serie, indice, plazo, resto, formula, copa
                  FROM fase3clases WHERE serie IN (?,?,?,?) AND fecha='2026-12-14'"""
    for serie, h, k, resto, formula, copa in base.execute(consulta, SERIES):
        i = int(resto)
        assert i <= h <= 4096
        u, f, estricto, marca = datos[i]
        llega = f is not None and f <= k
        fila = serie, h, i, k
        if serie == 'abc_calendario_uno':
            assert u and copa == (u <= k), fila
        elif serie == 'abc_reloj_cuatro':
            assert (formula, copa) == (llega, estricto and k >= 41), fila
        elif serie == 'abc_simultaneas':
            assert u and (formula, copa) == (llega and marca, llega), fila
        else:
            assert u and f, fila
            extra = f-u
            assert (formula, copa) == (extra <= k and extra % 19 == 0,
                                       extra <= k and extra % 19 != 0), fila
        cuenta[serie] += 1
    assert tuple(cuenta[s] for s in SERIES) == (86010, 25215, 8476, 25215), cuenta
    print('Observaciones verificadas por calendario', sorted(cuenta.items()))
    print('Fechas por aumento de plazo', sorted(aumentos.items()))


if __name__ == '__main__':
    lector = ArgumentParser(description=__doc__)
    lector.add_argument('--base', type=Path, default=AQUI.parents[1]/'afirmaciones.db')
    args = lector.parse_args()
    conexion = sqlite3.connect(args.base.resolve().as_uri()+'?mode=ro', uri=True)
    try:
        verificar(conexion)
    finally:
        conexion.close()
