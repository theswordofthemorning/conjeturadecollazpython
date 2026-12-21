"""Unión por producto de las clases ternarias y las continuaciones binarias."""
from argparse import ArgumentParser
from csv import DictReader
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir, LARGA

SIGNOS = 'libre izquierda derecha'.split()


def combinar(binarias, ternarias):
    return sum(binarias[q]*ternarias[q] for q in SIGNOS)


def anterior(r, b, visitas, directas, largas, libres):
    x = r % 65536
    antes = (largas[r, b] if x == LARGA else
             directas[r][f'hasta_{min(12, b)}']*3**max(0, b-12))
    saldo = libres[x]['nuevas_abiertas']*(3**b-antes)
    if r in visitas:
        v = visitas[r]
        if b >= v['nivel']:
            saldo -= v['binarias']*v['libres']*3**(b-v['nivel'])
        elif b >= v['tritos']:
            saldo -= v['binarias']*3**(b-v['tritos'])
    return saldo


def resumen(b, tabla, previas):
    d = 2**373*3**b
    m, s = max(tabla.values()), sum(tabla.values())
    r = min(k for k in tabla if tabla[k] == m)
    assert set(tabla) == set(previas) and len(tabla) == 6800
    assert all(0 < t <= previas[k] for k, t in tabla.items())
    return (b, r, m, d, s, max(previas.values())-m, sum(previas.values())-s,
            (d-m)*10**14//d, (6800*d-s)*10**14//(6800*d),
            sum(t < previas[k] for k, t in tabla.items()), len(tabla))


def ejecutar(args):
    e = args.evidencia
    d = {q['padre']: q for q in leer(e/'76.csv')}
    anteriores = {q['binario']: q for q in leer(e/'avisos.csv')}
    visitas = {q['padre']: q for q in leer(e/'visitasMixtas.csv')}
    largas = {(q['padre'], q['b']): q['union'] for q in leer(e/'derecha.csv')}
    previas = leer(e/'unionAvisos.csv')
    binarias = {q['binario']: q for q in leer(args.tablas/'ramasBinarias.csv')}
    mixtas = {q['padre']: q for q in leer(args.tablas/'ramasMixtas.csv')}
    assert set(mixtas) == set(visitas) and set(binarias) == set(anteriores)
    assert all(0 <= min(v[s] for s in SIGNOS) and max(v[s] for s in SIGNOS) == v['libre']
               for v in [*binarias.values(), *mixtas.values()])
    completa, especial = {}, {}
    with args.ternarias.open(encoding='utf-8') as f:
        for fila in DictReader(f):
            q = {k: int(v) for k, v in fila.items()}
            r, b, a = q['padre'], q['fijos'], q['nivel']
            if b:
                assert r in mixtas and b == visitas[r]['tritos']
                especial[r, a] = q
            else:
                completa[r, a] = q
                directas = sum(q[k] for k in ('d', 'di', 'dd', 'di_d'))
                if a <= 12:
                    assert directas == d[r][f'hasta_{a}']
                if r % 65536 == LARGA:
                    assert q['libre'] == q['derecha'] == 0
                    assert q['izquierda'] == 3**a-largas[r, a]
    assert len(completa) == 6800*15
    assert len(especial) == sum(15-v['tritos'] for v in visitas.values())
    iniciales, cruces, detalle, etiquetas = [], [], [], []
    for a in range(15):
        nuevos, originales, internos = {}, {}, {}
        for r in d:
            x = r % 65536
            q = completa[r, a]
            vivos = combinar(binarias[x], q)
            viejo = anterior(r, a, visitas, d, largas, anteriores)
            if (r, a) in especial:
                vivos -= combinar(mixtas[r], especial[r, a])
            if args.referencia:
                viejo = args.referencia[r, a]
            originales[r] = viejo
            nuevos[r] = vivos
            internos[r] = binarias[x]['libre']*(q['libre']+q['izquierda']+q['derecha'])
            if a == 14:
                detalle.append((r, q['libre'], q['izquierda'], q['derecha'], q['doble'],
                                q['d']+q['di']+q['dd']+q['di_d'], viejo, vivos, viejo-vivos))
            if args.detallado:
                etiquetas.append((r, a, vivos))
        if not args.referencia:
            assert max(originales.values()) == previas[a]['abiertas']
            assert sum(originales.values()) == previas[a]['suma']
        iniciales.append((a, sum(internos.values()), sum(nuevos.values())))
        cruces.append(resumen(a, nuevos, originales))
    columnas = ('cifras peor abiertas denominador suma ganadas_peor ganadas_total '
                'cobertura_x10a12 media_x10a12 padres_con_ganancia padres_con_resto')
    escribir(args.salida/'unionRamas.csv', columnas, cruces)
    escribir(args.salida/'porRama14.csv',
             'padre libre izquierda derecha doble directas antes abiertas ganadas', detalle)
    if args.detallado:
        escribir(args.detallado, 'padre nivel abiertas', etiquetas)
    for b, x, y in iniciales:
        assert y <= x
        if b in (0, 12, 14):
            q = cruces[b]
            print(b, 'peor', q[1], 'por padre', q[7], 'media', q[8], 'mejoran', q[9])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('evidencia', 'tablas', 'ternarias', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    p.add_argument('--referencia', type=Path)
    p.add_argument('--detallado', type=Path)
    args = p.parse_args()
    if args.referencia:
        args.referencia = {(v['padre'], v['nivel']): v['abiertas'] for v in leer(args.referencia)}
    ejecutar(args)
