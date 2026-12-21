"""Prueba de las tres visitas en una prolongación de unos con tritos fijos."""
from argparse import ArgumentParser
from csv import DictReader, writer
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from intervaloVisita import salto, visita


def precio(x, y, j, v, u):
    # El orden estricto en pendientes garantiza el orden estricto
    # en el representante para todas las filas de esta prueba.
    assert x >= 10**9 and (x-2)*3**v <= (y << j) <= (x+1000)*3**v
    cita = visita(x, y, v+u)
    if not cita:
        return (-1, -1, 0)
    p, d, z = cita
    assert 0 < z < x and salto(z, d) == (y, p)
    assert (3**v << d) <= (3**p << j)
    return cita


def trasladar(x, j, z, w, u, n, cero):
    if cero:
        if z % 2:
            x += 3**u << j
            z += 3**(w+u)
        z //= 2
        j += 1
    paso = 3**(w+u)
    q = (-(z+1)*pow(paso, -1, 2**n)) % 2**n
    x += (3**u*q << j)
    z = ((z+paso*q+1) >> n)*3**n-1
    return x, j+n, z, w+n


def verificar(op):
    u = op.tritos+2
    with op.minimos.open(encoding='utf-8') as f, op.salida.open('w', encoding='utf-8', newline='') as g:
        datos = writer(g, lineterminator='\n')
        datos.writerow('padre cero n j w x z pD dD yD pL dL yL pR dR yR'.split())
        for a in DictReader(f):
            r, t, x = (int(a[k]) for k in ('padre', 't', 'origen'))
            assert x == r+589824*t
            z, w = salto(x, op.fecha)
            pruebas = [(0, 0), (0, op.unos)]
            if r == 138399:
                pruebas.append((1, op.unos))
            if r == 248511:
                pruebas.append((0, 1))
            for c, n in pruebas:
                y, j, v, p = trasladar(x, op.fecha, z, w, u, n, c)
                assert x <= y < (3**u << j) and salto(y, j) == (v, p)
                assert (y-x) % (3**u << op.fecha) == 0 and v % 3
                datos.writerow((r, c, n, j, p, y, v, *precio(y, v, j, p, u),
                                *precio(y, v//3, j, p-1, u),
                                *precio(y, 3*v+v%3, j, p+1, u)))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for campo in ('minimos', 'salida'):
        p.add_argument('--'+campo, type=Path, required=True)
    for campo in ('fecha', 'tritos', 'unos'):
        p.add_argument('--'+campo, type=int, required=True)
    verificar(p.parse_args())
