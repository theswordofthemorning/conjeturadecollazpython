"""Sumar las excepciones de la reserva común por dos vías."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import escribir, leer
from intervaloVisita import salto


def superior(q):
    return (q.numerator+q.denominator-1)//q.denominator


def testigos(e):
    # Se reutilizan los dos censos de F4-134, incluidos los centros
    # que no daban reunión inmediata en la racha de unos.
    origen = {f['padre']: f for f in leer(e/'118.csv')}
    precios = {f['representante']: f for f in leer(e/'precios28.csv')}
    centros = Counter()
    for f in leer(e/'centros.csv'):
        v = origen[f['padre']]
        l, z, h = f['L'], f['z'], f['h']
        y, p = salto(z, l)
        assert z % 2 and p == v['peso16']+373+h
        assert y == f['destino'] and y+f['M'] == (v['destino16']+1)*3**h
        assert 1 <= f['M'] <= 2**h
        centros[f['padre']] += Fraction(3**746, 4**(l-16))
    n = 0
    for f in leer(e/'cotas.csv'):
        v = origen[f['padre']]
        p = precios[v['representante']]
        assert p['destino16'] == v['destino16']
        d = f['corte']
        razon = Fraction(3**373, 2**(d-16))
        escala = Fraction(65536, 3**v['peso16'])
        a = escala*(v['destino16']+1)
        ancho = escala+a*(Fraction(p['coste'], p['unidad'])+Fraction(d+1, p['techo']))/3
        c = ancho*razon+4*razon**2/3
        assert superior(c*10**15) == f['colax10a15']
        assert superior(centros[f['padre']]*10**15) == f['centrosx10a15']
        coste = f['colax10a15']+f['centrosx10a15']
        assert f['cotax10a15'] == coste
        n += coste
    assert len(origen) == len(precios) == len(leer(e/'cotas.csv')) == 6800
    assert n == sum(v['cotax10a15'] for v in leer(e/'cotas.csv'))
    return n


def observar(op):
    datos = leer(op.momentos)
    filas = []
    for m in sorted({a['m'] for a in datos}):
        grupo = [a for a in datos if a['m'] == m]
        no_vacios = [f for f in grupo if f['cantidad'] > 0]
        for f in grupo:
            assert f['suma']**2 <= f['cantidad']*f['cuadrados']
            assert 2**f['m'] <= 3**f['s'] < 3*2**f['m']
            assert f['largo']+f['E'] == f['m']+f['j']
        pico, e, j = max((Fraction(f['cuadrados'], f['cantidad'] << (2*(m+f['j']))),
                          f['E'], f['j']) for f in no_vacios)
        filas.append((m, len(grupo), len(no_vacios), e, j, superior(pico*10**6)))
    escribir(op.resumen, 'm casos positivos E j maximo_medio_x10a6', filas)
    assert len(datos) == len({(f['m'], f['E'], f['j']) for f in datos}) == 412
    n = testigos(op.evidencia)
    print('Excepciones iniciales a escala 10^15', n)
    assert n == 2395315550989 and n+4*10**9 < 24*10**11
    print('Casos de rutas', len(datos), 'positivos', sum(f[2] for f in filas))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for nombre in ('evidencia', 'momentos', 'resumen'):
        p.add_argument('--'+nombre, type=Path, required=True)
    observar(p.parse_args())
