"""Comparar dos visitas de la izquierda en la primera corrección."""
from argparse import ArgumentParser
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from intervaloVisita import salto, visita
from inicioDesdeCero import escribir
from saldoImpar import GRUPO

PILOTOS = (447938559, 1853030399)


def comprobar(op):
    x1, x2 = PILOTOS
    a = {}
    for s in (op.datos/'a37.saldo').read_text().splitlines():
        j, x, d, l, r = map(int, s.split())
        if x % 2**37 in PILOTOS:
            assert j == 37 and x not in a and d > 0 and l == 0
            a[x] = d, l, r
    assert a.keys() == set(PILOTOS)
    claves = {}
    with (op.original/'claves').open() as f:
        for s in f:
            x, k = map(int, s.split())
            if x in PILOTOS:
                claves[k] = x
    columnas = {}
    with (op.original/'ta').open() as f:
        for r in GRUPO:
            for k in range(100590):
                s = next(f)
                if r == 262143 and k in claves:
                    columnas[claves[k]] = list(map(int, s.split()))
        assert not f.read()
    informe = []
    for x in PILOTOS:
        q = (262143-x)*pow(2**37, -1, 9) % 9
        t = (x+2**37*q-262143)//589824
        assert 262143+589824*t == x+2**37*q
        z, w = salto(x, 37)
        p, h, y = visita(x, z//3, 16)
        assert 10 < p <= 16 and salto(y, h) == (z//3, p)
        factor = 3**(w-1-p) << h
        assert y < x and factor < 2**37 and salto(y+factor*q, h)[0] == salto(x+2**37*q, 37)[0]//3
        fila = columnas[x]
        d, l, r = a[x]
        for b in range(15):
            cl, cr, ambos = fila[3*b:3*b+3]
            ganan = d*ambos+r*(cl-ambos)+l*(cr-ambos)
            assert (ganan == 0) == (x == x1)
            if x == x2:
                assert cl == cr == ambos and ganan == d*ambos
            informe.append((x, q, t, z, w, y, p, h, factor, d, l, r, b, cl, cr, ambos, ganan))
    escribir(op.salida, 'x q t z w y p d factor libre veto0 veto1 b cl cr ambos ganan', informe)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for f in ('original', 'datos', 'salida'):
        p.add_argument('--'+f, type=Path, required=True)
    comprobar(p.parse_args())
