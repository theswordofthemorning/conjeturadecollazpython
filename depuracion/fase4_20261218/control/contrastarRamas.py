"""Contraste del cruce por partes disjuntas según los signos que quedan posibles."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path


def filas(archivo):
    with archivo.open(encoding='utf-8') as f:
        for fila in DictReader(f):
            yield {k: int(v) for k, v in fila.items()}


def separar(fila):
    ambos = fila['izquierda']+fila['derecha']-fila['libre']
    solo_uno, solo_cero = fila['izquierda']-ambos, fila['derecha']-ambos
    assert min(ambos, solo_uno, solo_cero) >= 0
    return solo_cero, solo_uno, ambos


def descontar(signos, q):
    n = 3**(q['nivel']-q['fijos'])
    assert n == sum(q[v] for v in ('libre', 'izquierda', 'derecha', 'doble', 'd', 'di', 'dd', 'di_d'))
    c, u, a = signos
    # Si llegan socios a los dos destinos o al sitio mismo,
    # todos los recorridos salen. De los otros sólo sale un signo forzado.
    cerradas = n-q['libre']-q['izquierda']-q['derecha']
    return (c+u+a)*(n-cerradas)-c*q['izquierda']-u*q['derecha']


def verificar(args):
    b = {z['binario']: separar(z) for z in filas(args.tablas/'ramasBinarias.csv')}
    v = {z['padre']: separar(z) for z in filas(args.tablas/'ramasMixtas.csv')}
    assert Counter(x[2] for x in b.values()) == {0: 804, 2: 556}
    assert len(v) == 21
    registradas = {(z['padre'], z['nivel']): z['abiertas'] for z in filas(args.detalle)}
    assert len(registradas) == 6800*15
    ganadas = Counter()
    inicial = Counter()
    especial = Counter()
    entradas = set()
    for q in filas(args.ternarias):
        r, i = q['padre'], q['nivel']
        x = r % 65536
        if q['fijos']:
            especial[r, i] += descontar(v[r], q)
        else:
            assert (r, i) not in inicial
            inicial[r, i] = descontar(b[x], q)
            if i == 0:
                assert q['libre']+q['izquierda'] == 1
                if q['izquierda']:
                    entradas.add(x)
                    assert not b[x][0] and not b[x][2]
            if i == 12:
                ganadas[r] = -(q['d']+q['di']+q['dd']+q['di_d'])*9
            if i == 14:
                ganadas[r] += q['d']+q['di']+q['dd']+q['di_d']
    assert len(entradas) == 610 and min(ganadas.values()) > 0
    assert inicial-especial == registradas and set(especial) <= set(inicial)
    acumulado = {r: 1 << 373 for r in ganadas}
    for f in filas(args.tablas/'unionRamas.csv'):
        i = f['cifras']
        an = 3**i*(1 << 373)
        assert f['denominador'] == an
        cuenta = {r: registradas[r, i] for r in ganadas}
        assert all(0 < n <= (3 if i else 1)*acumulado[r] for r, n in cuenta.items())
        acumulado = cuenta
        mayor = max(cuenta.values())
        assert f['abiertas'] == mayor and f['suma'] == sum(cuenta.values())
        assert f['peor'] == min(r for r in cuenta if cuenta[r] == mayor)
        for n, d, nombre in ((mayor, an, 'cobertura'), (f['suma'], 6800*an, 'media')):
            x = f[nombre+'_x10a12']
            assert x*d < (d-n)*10**14 < (x+1)*d
    print('Descuentos, niveles y redondeos verificados.', len(registradas), 'cuentas.')


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('tablas', 'ternarias', 'detalle'):
        p.add_argument('--'+campo, type=Path, required=True)
    verificar(p.parse_args())
