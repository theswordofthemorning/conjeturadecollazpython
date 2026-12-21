"""Primer hueco al imponer la fecha 390 para el origen y dieciséis tritos o menos."""
from argparse import ArgumentParser
from collections import defaultdict
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from potenciasVisita import camino, probar


def cinetica(x, j, u):
    ruta, w = camino(x, j)
    z = ruta[-1]
    assert min(ruta[:-1]) == x
    if z < x:
        return w, 0, 0, z
    datos = probar(x, j, u-2)
    return w, *datos[2:5]


def candidatas(padre, t):
    a = padre+589824*t
    assert a >= 10**9
    certificados = []
    for bit in (0, 1):
        x = a+((3**16*bit) << 389)
        w, p, d, y = cinetica(x, 390, 16)
        if p == -1:
            certificados.extend([15, -1, -1, 0])
            continue
        assert p <= w+16 and (3**w << d) <= 3**p << 390
        b = max(0, p-w-2)
        # Trasladar desde la rama con 16 tritos al primer representante
        # de la rama con b+2 tritos y verificar el orden allí.
        X = a+((3**(b+2)*bit) << 389)
        q, resto = divmod(x-X, 3**(b+2) << 390)
        assert q >= 0 and not resto
        Y = y-(q*3**(w+b+2-p) << d)
        trayectoria, k = camino(X, 390)
        otra, m = camino(Y, d)
        assert 0 < Y < X and k == w and p == m and trayectoria[-1] == otra[-1]
        certificados.extend((b, p, d, Y))
    return (padre, t, max(certificados[0], certificados[4]), *certificados)


def ejecutar(op):
    lista = defaultdict(list)
    for f in leer(op.entrada):
        lista[f['padre']].append(f['t'])
    filas = []
    minimos = []
    for r, valores in sorted(lista.items()):
        pruebas = [candidatas(r, t) for t in sorted(valores)]
        filas.extend(pruebas)
        minimos.append((r, *(min(f[1] for f in pruebas if f[2] > b) for b in range(15))))
    assert len(filas) == 8704 and len(minimos) == 6800
    escribir(op.salida/'fechas390.csv', 'padre t nivel b0 p0 d0 y0 b1 p1 d1 y1', filas)
    escribir(op.salida/'primeroH.csv', 'padre '+' '.join('nivel'+str(b) for b in range(15)), minimos)
    print('Certificados a fecha 390', len(filas), sum(1 for f in filas if f[2] <= 14))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--entrada', type=Path, required=True)
    p.add_argument('--salida', type=Path, required=True)
    ejecutar(p.parse_args())
