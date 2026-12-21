"""Contrastar las cuentas comunicadas por Codex B contra todos los padres de F4-259."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir

GRUPO = [65535, 262143, 327679, 458751, 524287]


def huella(p):
    with p.open('rb') as f:
        h = sha256()
        for datos in iter(lambda:f.read(1024*1024), b''):
            h.update(datos)
    return h.hexdigest()


def tabla(p, anterior):
    def cargar(f):
        n, *filas = f.read_text().splitlines()
        arcos = [tuple(map(int, v.split())) for v in filas]
        assert int(n) == len(arcos)
        return arcos

    v = cargar(p)
    assert len(v) == 302 and v[1][:3] == (1, 1, 0) and v[2][:3] == (1, 3, -2)
    assert len({a[:3] for a in v[1:]}) == 301
    for x, y in zip(cargar(anterior), v):
        assert x[:3] == y[:3] and all(a == 0 or a == b for a, b in zip(x[3:], y[3:]))
    for i, (a, b, c, l, r) in enumerate(v):
        assert a > 0 and b > 0 and a % 2 and b % 2
        for bit, z in enumerate((l, r)):
            assert 0 <= z < len(v)
            if not z:
                continue
            # Relación b Y = a X + c entre sitios de igual reloj.
            p, q, d = v[z][:3]
            y = (bit+c) % 2
            assert (p*b*3**bit, p*b*bit+2*b*d) == (q*3**y*a, q*(3**y*c+b*y))
    return v


def combinar(datos, saldo, directorio, detalle):
    inicial = {(v['padre'], v['nivel']):v['abiertas'] for v in leer(datos)}
    assert len(inicial) == 6800*15
    final = inicial.copy()
    for r, k, a, f, d, N in saldo:
        assert r in GRUPO and r % 65536 == 65535 and N == 3**k << 373
        assert a == final[r, k] == inicial[r, k] and a == f+d and a > f > 0
        final[r, k] = f
    assert len(saldo) == 75
    lineas = []
    for k in range(15):
        N = 3**k << 373
        actual = [(v, -r) for (r, b), v in final.items() if k == b]
        pendientes, r = max(actual)
        total = sum(v for v, _ in actual)
        suma = sum(v for (r, b), v in inicial.items() if b == k)
        assert all(0 < v <= (3*final[-i, k-1] if k else N) for v, i in actual)
        arriba = sum(v*10**7 < N for v, _ in actual)
        assert len(actual) == 6800
        linea = (k, -r, pendientes, N, total, 10**14*(N-pendientes)//N,
                 10**14*(6800*N-total)//(6800*N), suma-total, arriba)
        lineas.append(linea)
        if k in (0, 14):
            print('Nivel y peor', k, -r, 'cobertura y media a escala 10^12', *linea[5:7],
                  'padres sobre el umbral', arriba)
    escribir(directorio/'union.csv', 'nivel peor abiertas denominador suma cobertura media descuento superan', lineas)
    escribir(directorio/'saldo.csv', 'padre nivel antes despues descuento denominador', saldo)
    escribir(detalle, 'padre nivel abiertas', [(r, b, f) for (r, b), f in sorted(final.items())])
    return lineas


def contrastar(op):
    b = op.vecino
    tabla(b/'CodexB300.txt', op.anterior)
    saldo = [tuple(f.values()) for f in leer(b/'CodexBSaldo300p.csv')]
    u = combinar(op.datos, saldo, op.salida, op.detalle)
    assert [f[:-1] for f in u] == [tuple(f.values()) for f in leer(b/'CodexBUnion300p.csv')]
    fuentes = ['CodexB300.txt','CodexBSaldo300p.csv','CodexBUnion300p.csv']
    for nombre in fuentes:
        print(huella(b/nombre), nombre)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('vecino', 'anterior', 'datos', 'salida', 'detalle'):
        p.add_argument('--'+c, type=Path, required=True)
    contrastar(p.parse_args())
