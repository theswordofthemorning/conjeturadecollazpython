"""Proyectar la precisión 14 de 36 a 34 y comparar las dos descomposiciones."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from proyectarLargas import signo
from saldoImpar import GRUPO, huella, combinar
from proyectarCasas import contar, prefijos


def verificar(ruta, archivo, nombre):
    esperado, = [v.split()[0] for v in archivo.read_text().splitlines()
                 if v.split()[1] == nombre]
    if huella(ruta) != esperado:
        raise ValueError(f'Cambia {ruta.name} frente a {nombre}')


def proyectar(op):
    b, c, d, s = op.fuentes, op.corte, op.datos, op.salida
    s.mkdir(exist_ok=True)
    agregados = defaultdict(lambda: [0, 0, 0])
    total = 0
    for x, v in prefijos(d):
        k = x % 2**34
        t = signo(x, 36)
        assert min(v) >= 0 and 0 < sum(v) <= 1 << (389-36)
        for a in range(3):
            agregados[k][a if t == -1 else t] += v[a]
        total += 1
    assert total == 433970 and len(agregados) == 112928
    with (s/'v300p').open('w', encoding='ascii') as f:
        print('cabecera,libre,izquierda,derecha', file=f)
        for i in range(2**18):
            x = 65535+(i << 16)
            a, z, w = agregados.get(x, (0, 0, 0))
            print(x, a+z+w, z+w, a+w, sep=',', file=f)
    verificar(s/'v300p', b/'CodexBHuellasCinco.txt', 'v14')
    # Las columnas en 34 se obtienen de las firmas F4-255, por sus claves.
    por_clave = [[0, 0, 0] for _ in range(27054)]
    with (c/'clases34').open() as f:
        for l in f:
            x, i = map(int, l.split())
            for a, n in enumerate(agregados.pop(x)):
                por_clave[i][a] += n
    assert not agregados
    saldo = []
    previo = contar(op.previos)
    with (c/'ternA34').open() as f:
        for r in GRUPO:
            valores = [0]*15
            for a, z, w in por_clave:
                col = list(map(int, next(f).split()))
                assert len(col) == 45
                for i in range(15):
                    p, q, t = col[3*i:3*i+3]
                    valores[i] += a*p+z*q+w*(p+q-t)
            for i, n in enumerate(valores):
                m = previo[r, i]
                saldo.append((r, i, m, n, m-n, 3**i << 373))
        assert not f.read()
    assert saldo == [tuple(v.values()) for v in leer(b/'CodexBCinco14.csv')]
    combinar(op.previos, saldo, s, s/'detalle')
    verificar(s/'detalle', b/'CodexBHuellasTodos.txt', 'J23_14/detalle')
    print('Proyección exacta en 34, 75 valores y 102000 saldos comparados con Codex B')


def comparar(op):
    # 00: trece y 34. 10: catorce y 34. 01: trece y 36. 11: ambas.
    # Para poder hablar de intersección real, las casillas binarias
    # que admiten ambos signos deben conservarlos al subir de 13 a 14.
    iguales = [0, 0]
    with (op.corte/'prefijos36').open() as f, (op.datos/'prefijos').open() as g:
        for s, t in zip(f, g, strict=True):
            x, d, l, r = map(int, s.split())
            y, e, m, n = map(int, t.split())
            assert x == y and d >= e and l >= m and r >= n
            assert l+r-d == m+n-e and l+r-d in (0, 2)
            iguales[(l+r-d)//2] += 1
    assert iguales == [156063, 277907]
    u = [contar(op.corte/f) for f in ('detalleCasas', 'detalle36')]
    u.extend(contar(d/'detalle') for d in (op.salida, op.datos))
    assert all(z.keys() == u[0].keys() and len(z) == 102000 for z in u)
    tabla = []
    medidas = []
    cruces = []
    for k in range(15):
        N = 3**k << 373
        partes = [0]*4
        for r, b in u[0]:
            if b != k:
                continue
            a, c, p, d = [v[r, b] for v in u]
            assert 0 < d <= min(c, p) <= max(c, p) <= a <= N and p < a
            assert (r in GRUPO) == (c < a) == (d < p)
            inter = (a-c)-(p-d)
            assert 0 <= inter <= min(a-c, a-p)
            for i, n in enumerate((a-p, a-c, inter, a-d)):
                partes[i] += n
            if r in GRUPO:
                tabla.append((r, b, a, c, p, d, inter, p-d, c-d))
            if a*10**7 >= N > d*10**7:
                cruces.append((r, b, a, d, N))
        assert partes[0]+partes[1]-partes[2] == partes[3]
        medidas.append((k, *partes))
    escribir(op.datos/'solapes.csv', 'padre b trece34 trece36 catorce34 catorce36 comunes solo36 solo14', tabla)
    escribir(op.datos/'medidas.csv', 'b precision fecha interseccion union', medidas)
    escribir(op.datos/'cruces.csv', 'padre b antes ahora total', cruces)
    print('Mejoras a 14 tritos', medidas[-1], 'cruzan', [(r, b) for r, b, *_ in cruces])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for c in ('datos', 'fuentes', 'corte', 'salida', 'previos'):
        p.add_argument('--'+c, type=Path, required=True)
    p.add_argument('--modo', choices=('proyectar', 'comparar'), required=True)
    op = p.parse_args()
    (proyectar if op.modo == 'proyectar' else comparar)(op)
