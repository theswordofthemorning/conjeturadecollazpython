"""Descontar las visitas de los mínimos después de la unión de F4-255."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from cruceRamas import resumen
from inicioDesdeCero import leer, escribir, camino
from intervaloVisita import visita
from repartirRamas import Profunda


def fecha_signo(ruta, j):
    i = next(i for i in range(j, len(ruta)-1) if ruta[i] % 3 == 1)
    return i, ruta[i] % 2


def entrada(ruta, pesos, j):
    # Columna que le corresponde al mínimo de la criba con signo.
    z = ruta[j]
    w = pesos[j]
    fecha, s = fecha_signo(ruta, j)
    b = 15
    for y, v in ((z, w), (3*z+z%3, w+1) if s else (z//3, w-1)):
        r = visita(ruta[0], y, v+16)
        if r is not None:
            p, d, _ = r
            assert 3**v << d <= 3**p << j
            b = min(b, max(0, p-v-2))
    return b, fecha, s


def supervive(q, x, modo):
    # Leer las ocho prolongaciones físicas y controlar en 392 sólo D.
    bits = 0
    for t in range(8):
        q.pedidos.clear()
        q.prefijo(x+(t << 389), 392, modo)
        if q.pedidos:
            (_, w, z, _), = q.pedidos
            if 7863*w-4961*392 >= q.ganancia(z, 13):
                bits |= 1 << t
    return bits


def citado(x, r, a, citas):
    return any(v['tritos'] <= a and v['padre'] % 65536 == r % 65536
               and (x-v['origen']) % v['paso_origen'] == 0
               for v in citas)


def contrastar(op):
    e = op.evidencia
    assert sha256(op.pares.read_bytes()).hexdigest() == (e/'pares34.sha256').read_text().strip()
    pares = {int(l.split()[0]) for l in op.pares.read_text().splitlines()}
    datos = {a['padre']: a for a in leer(e/'minimos373.csv')}
    previos = {a['padre']: a for a in leer(e/'visitas49.csv')}
    avisos = {a['binario']: a['modo'] for a in leer(e/'avisos.csv')}
    citas = leer(e/'sociosMinimos.csv') + leer(e/'sociosCompletos.csv')
    q = Profunda(op)
    nuevas = []
    razones = Counter()
    for v in leer(op.perfil):
        r, b = v['padre'], v['finito']
        if b > 14:
            continue
        x = datos[r]['origen']
        if citado(x, r, b, citas):
            razones['citas'] += 1
            continue
        if x % 2**34 in pares or previos[r]['exponente49'] or previos[r]['vecino'] >= 0:
            razones['parejas'] += 1
            continue
        ruta, pesos = camino(x, 389)
        assert x >= 10**9 and r % 65536 == x % 65536
        j = 34 if r % 65536 == 65535 else 16
        inicial, i, signo = entrada(ruta, pesos, j)
        if inicial <= b:
            razones['entrada'] += 1
            continue
        if previos[r]['altura'] >= 0:
            razones['diez'] += 1
            continue
        bits = supervive(q, x, avisos[r % 65536])
        if not bits:
            razones['trece'] += 1
            continue
        assert r % 65536 != 65535
        nuevas.append((r, x, b, i, signo, bits, inicial))
    print('Ya incluidas al nivel de su primer pase', razones, flush=True)
    print('Faltan', nuevas, flush=True)
    assert sorted(t[0] for t in nuevas) == [248511, 423151]
    return nuevas, citas


def unir(op):
    nuevas, citas = contrastar(op)
    e = op.evidencia
    assert sha256(op.columnas.read_bytes()).hexdigest() == (e/'ramas/columnas.sha256').read_text().strip()
    tabla = {(a['padre'], a['nivel']): a for a in leer(op.columnas) if a['fijos'] == 0}
    previo = {(t['padre'], t['nivel']): t['abiertas'] for t in leer(op.previo)}
    assert len(tabla) == len(previo) == 102000
    anterior = leer(e/'corte34/union.csv')
    saldo, retiro = [], {}
    for r, x, b, i, s, bits, inicial in nuevas:
        assert b == 0 and inicial == 15
        assert all((v['padre']-r) % 65536 or (v['origen']-x) % (1 << max(v['j'], 16)) for v in citas)
        for k in sorted(k for k, a in previo if a == 0 and k % 65536 == r % 65536):
            for a in range(15):
                t = tabla[k, a]
                c = t['libre']+t['izquierda' if s else 'derecha']
                assert (k, a) not in retiro and 0 < c <= 3**a
                retiro[k, a] = c
                saldo.append((r, k, a, i, s, bits, c))
    assert len(saldo) == 150
    escribir(op.salida/'saldoRacha.csv', 'base padre nivel fecha signo mascara descuento', saldo)
    union, detalle = [], []
    for a in range(15):
        base = {k: v for (k, b), v in previo.items() if b == a}
        assert max(base.values()) == anterior[a]['abiertas'] and sum(base.values()) == anterior[a]['suma']
        nuevo = {k: v-retiro.get((k, a), 0) for k, v in base.items()}
        union.append(resumen(a, nuevo, base))
        detalle.extend((k, a, v) for k, v in nuevo.items())
    escribir(op.salida/'unionRacha.csv', ' '.join(anterior[0]), union)
    escribir(op.detalle, 'padre nivel abiertas', detalle)
    for a in (0, 14):
        print('Nivel', a, 'mejoran', union[a][9], 'ganancia', union[a][6])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('inversas', 'evidencia', 'perfil', 'pares', 'columnas', 'previo', 'salida', 'detalle'):
        p.add_argument('--'+campo, type=Path, required=True)
    p.set_defaults(respuestas=None, tritos=13)
    unir(p.parse_args())
