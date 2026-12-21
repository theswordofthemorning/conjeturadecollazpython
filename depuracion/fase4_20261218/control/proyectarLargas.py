"""Control en la fecha antigua, con cada continuación puesta en su signo."""
from argparse import ArgumentParser
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from saldoImpar import GRUPO
from intervaloVisita import salto, visita


def signo(x, j):
    z = (x//65536+1)*43046721-1
    s = -1
    for i in range(16, j):
        if i >= 34 and z % 3 == 1:
            s = z % 2
            break
        z = ((3*z+1) if z % 2 else z)//2
    return s


def piloto(x, padre, j):
    a = x+(2**j)*((padre-x)*pow(2**j, -1, 9) % 9)
    assert (a-padre) % 589824 == 0
    z, w = salto(a, j)
    testigos = []
    for destino, v in ((z, w), (z//3, w-1), (3*z+z % 3, w+1)):
        t = visita(a, destino, v+2)
        if t is not None:
            p, d, y = t
            assert 0 < y < a and 2**d*3**v <= 2**j*3**p
            assert salto(y, d) == (destino, p)
        testigos.extend(t or (-1, -1, -1))
    return a, z, w, *testigos


def contrastar(op):
    t, d, j = op.corte, op.datos, op.fecha
    grupos = dict(tuple(map(int, l.split())) for l in (t/'clases34').read_text().splitlines())
    antiguos = {}
    with (t/'v300p').open() as f:
        next(f)
        for l in f:
            x, n, iz, dr = map(int, l.split(','))
            if n:
                antiguos[x] = [n-iz, n-dr, iz+dr-n]
    assert len(antiguos) == 112928 and grupos.keys() == antiguos.keys()
    ramas = []
    mayor = 0
    tipos = Counter()
    with (d/'claves').open() as f, (d/'prefijos').open() as g:
        for a, b in zip(f, g, strict=True):
            x, k = map(int, a.split())
            y, m, iz, dr = map(int, b.split())
            h = y % 2**34
            assert x == y and m > 0
            s = signo(x, j)
            val = antiguos[h]
            u, v, w = m-iz, m-dr, iz+dr-m
            if s != -1:
                val[s] -= m
            else:
                val[0] -= u
                val[1] -= v
                val[2] -= w
            mayor = max(mayor, k)
            ramas.append((x, s, grupos[h], k, u, v, w))
            tipos[s] += 1
    assert all(max(z) == min(z) == 0 for z in antiguos.values())
    print('Prefijos por signo ya resuelto o pendiente', sorted(tipos.items()), flush=True)
    control = {(v['padre'], v['nivel']): v['descuento'] for v in leer(d/'saldo.csv')}
    reporte = []
    ejemplos = []
    with (t/'ternA34').open() as f, (d/'tb').open() as g:
        for padre in GRUPO:
            anterior = [list(map(int, next(f).split())) for _ in range(27054)]
            actual = [list(map(int, next(g).split())) for _ in range(1+mayor)]
            cambiadas = [0]*15
            agotadas = [0]*15
            ganadas = [0]*15
            primero = None
            for x, s, a, b, l, r, c in ramas:
                u, v = anterior[a], actual[b]
                for k in range(15):
                    i = 3*k
                    iz, dr, dos = u[i:i+3]
                    p, q, z = v[i:i+3]
                    antes = iz+dr-dos
                    if s != -1:
                        iz = dr = antes = u[i+s]
                    nuevo = p+q-z
                    assert p <= iz and q <= dr and nuevo <= antes
                    delta = l*(iz-p)+r*(dr-q)+c*(antes-nuevo)
                    ganadas[k] += delta
                    if delta:
                        cambiadas[k] += 1
                        agotadas[k] += (l*p+r*q+c*nuevo == 0)
                        if not k and primero is None:
                            primero = x
                            traza = piloto(x, padre, j)
                            dd, di, de = (traza[i] >= 0 for i in (3, 6, 9))
                            assert (p, q, z) == (int(not(dd or di)), int(not(dd or de)), int(not(dd or di or de)))
                            ejemplos.append((padre, x, s, l, r, c, iz, dr, p, q, delta, *traza))
            for k in range(15):
                assert control[padre, k] == ganadas[k] > 0
                reporte.append((padre, k, cambiadas[k], agotadas[k]))
            print('Padre', padre, 'cambian', cambiadas[0], cambiadas[14], 'primero', primero, flush=True)
        assert not f.read() and not g.read()
    campos = 'padre x signo izq der ambas cl34 cr34 cl cr ganadas origen z w pd dd yd pl dl yl pr dr yr'
    escribir(d/'piloto.csv', campos, ejemplos)
    escribir(d/'cambios.csv', 'padre nivel cambian agotadas', reporte)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for s in ('datos', 'corte'):
        p.add_argument('--'+s, type=Path, required=True)
    p.add_argument('--fecha', type=int, required=True)
    contrastar(p.parse_args())
