"""Primera cita física, guardando el dueño de cada sitio y la pendiente con que llegó."""
from argparse import ArgumentParser
from pathlib import Path
import csv


def paso(z):
    return (3*z+1)//2 if z % 2 else z//2


def duenos(op):
    # En el ciclo de 1 cada vuelta completa multiplica el precio por 3/4.
    vistos = {1: (1, 0, 0), 2: (1, 1, 1)}
    with op.salida.open('x', newline='') as f:
        salida = csv.writer(f, lineterminator='\n')
        salida.writerow('x,j,y,d,z,w,p'.split(','))
        for x in range(2, op.hasta+op.plazo+1):
            z, j, w = x, 0, 0
            while z not in vistos:
                assert j < op.plazo and 3**w >= 1 << j
                vistos[z] = x, j, w
                w += z % 2
                z = paso(z)
                j += 1
            y, d, p = vistos[z]
            assert 0 < y < x and (3**w << d) <= (3**p << j)
            if x <= op.hasta:
                salida.writerow([x, j, y, d, z, w, p])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--plazo', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    duenos(p.parse_args())
