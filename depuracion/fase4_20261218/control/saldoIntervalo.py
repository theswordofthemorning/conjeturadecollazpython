"""Cruce exacto de las doce familias con los controles ya aplicados."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from intervaloVisita import visita
from inicioDesdeCero import leer, escribir, camino
from cruceRamas import resumen


def invertir(x, z, w, b):
    # Representante fijo de la columna. El visitante crece al mover
    # x en un paso de toda la clase ternaria de esta columna.
    m = 589824*3**b

    def bajar(y, d, p):
        if y < x and d <= m:
            return True
        if d << p > m*3**p:
            return False
        if p and y % 3 == 2 and bajar((2*y-1)//3, 2*(d//3), p-1):
            return True
        return bajar(2*y, 2*d, p)

    return bajar(z, 3**(w+2+b), w+2+b)


def restringidas(r, v, signo, b):
    a = v['tritos']
    assert a >= 9 and b >= a and signo == 1
    quedan = 0
    for t in range(v['t'] % 3**a, 3**b, 3**a):
        x = r+589824*t
        assert x > 10**9
        u, q = camino(x, 16)
        z, w = u[-1], q[-1]
        for y, g in ((z, w), (3*z+z%3, w+1)):
            c = visita(x, y, g+2+b)
            if c:
                p, d, _ = c
                assert 2**d*3**g <= 65536*3**p
            assert bool(c) == invertir(x, y, g, b)
            if c:
                break
        else:
            quedan += 1
    return quedan


def verificar(args):
    e = args.evidencia
    adicionales = leer(e/'sociosCompletos.csv')
    fijas = {a['padre']: (a['j'], a['w'], a['z'], a['marca']) for a in leer(args.fichas)}
    assert len(fijas) == len(adicionales) == len({a['padre'] % 65536 for a in adicionales}) == 12
    consultas = {}
    original = []
    for fila in args.respuestas.read_text(encoding='utf-8').splitlines(True):
        j, w, z, f, n = map(int, fila.split())
        if (j, w, z, f) in fijas.values():
            consultas[j, w, z, f] = n
        else:
            original.append(fila)
    huella = (e/'ramas/13/respuestas.sha256').read_text(encoding='utf-8').strip()
    assert len(consultas) == 12 and sha256(''.join(original).encode()).hexdigest() == huella
    assert sha256(args.ternarias.read_bytes()).hexdigest() == (e/'ramas/columnas.sha256').read_text().strip()
    assert sha256(args.pares.read_bytes()).hexdigest() == (e/'pares34.sha256').read_text().strip()
    pares = {int(l.split()[0]) for l in args.pares.read_text().splitlines()}
    anteriores = leer(e/'sociosMinimos.csv')
    previo = {(v['padre'], v['nivel']): v['abiertas'] for v in leer(args.previo)}
    entrada = {(v['padre'], v['nivel'], v['fijos']): v for v in leer(args.ternarias)}
    anterior = leer(e/'ramas/13/unionRamas.csv')
    assert len(previo) == 15*6800 and len(entrada) == 102036
    retiro = Counter()
    saldos = []
    for v in adicionales:
        r, x, j, a = (v[k] for k in ('padre', 'origen', 'j', 'tritos'))
        assert x % 65536 != 65535 and x % 2**34 not in pares and j > 34
        cuenta = consultas[fijas[r]]
        ruta, _ = camino(x, j)
        fecha = next(i for i in range(16, j) if ruta[i] % 3 == 1)
        signo = ruta[fecha] % 2
        campo = 'izquierda' if signo else 'derecha'
        especial = {}
        for h in anteriores:
            if (x-h['origen']) % 2**min(j, h['j']):
                continue
            # El único solape que puede quedar es con un prefijo mixto
            # de fecha <=16, que cubre su columna ternaria entera.
            if h['tritos']:
                if h['padre'] % 65536 == r % 65536:
                    assert not a and h['j'] <= 16
                    especial[h['padre']] = h['tritos']
            elif r % 65536 == h['padre'] % 65536:
                raise AssertionError('Solape binario')
        filas = [r] if a else [k for k, b in previo if b == 0 and k % 65536 == r % 65536]
        assert len(filas) == (1 if a else 5)
        for k in sorted(filas):
            for b in range(a, 15):
                if a:
                    columnas = restringidas(k, v, signo, b)
                else:
                    t = entrada[k, b, 0]
                    columnas = t['libre']+t[campo]
                    if k in especial and especial[k] <= b:
                        g = entrada[k, b, especial[k]]
                        columnas -= g['libre']+g[campo]
                assert 0 <= columnas <= 3**(b-a)
                retiro[k, b] = cuenta*columnas
                saldos.append((r, k, b, fecha, signo, cuenta, columnas, retiro[k, b]))
    escribir(args.salida/'saldoIntervalo.csv',
             'inicial padre nivel fecha signo continuaciones columnas descuento', saldos)
    filas = []
    for b in range(15):
        p = {r: n for (r, i), n in previo.items() if i == b}
        nuevo = {r: n-retiro[r, b] for r, n in p.items()}
        assert max(p.values()) == anterior[b]['abiertas'] and sum(p.values()) == anterior[b]['suma']
        filas.append(resumen(b, nuevo, p))
        if b in (0, 14):
            print('Nivel', b, 'mejoran', filas[-1][9], 'ganancia', filas[-1][6])
    escribir(args.salida/'unionIntervalo.csv', ' '.join(anterior[0]), filas)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('evidencia', 'fichas', 'pares', 'respuestas', 'previo', 'ternarias', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    verificar(p.parse_args())
