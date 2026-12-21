"""Primeros dueños por precio y orden, truncando cada ruta por su propia pérdida."""
from argparse import ArgumentParser
from pathlib import Path
import csv


def corto(x, plazo):
    a, b, w = 1, 0, 0
    for i in range(plazo+1):
        z, r = divmod(a*x+b, 1 << i)
        assert not r
        yield i, w, z, a
        if z % 2:
            w += 1
            a *= 3
            b = 3*b+(1 << i)
    raise RuntimeError('No se justificó el corte')


def principal(op):
    # Se procesa toda ruta hasta el primer precio menor que uno, aun si
    # ya había un dueño. Para el orden físico basta el primer descenso.
    fisicos = {1: (1, 0, 0), 2: (1, 1, 1)}
    altos = {}
    for y in range(1, op.hasta+op.plazo+1):
        fin_a = False
        fin_b = y == 1 or y > op.hasta
        for d, peso, z, a in corto(y, op.plazo):
            fin_a |= a < 1 << d
            fin_b |= z < y
            if fin_a and fin_b:
                break
            if not fin_a:
                otro = altos.get(z)
                if otro is None or (a << otro[1]) > (otro[3] << d):
                    altos[z] = y, d, peso, a
            if not fin_b and z not in fisicos:
                fisicos[z] = y, d, peso

    with op.salida.open('x', newline='') as f:
        salida = csv.writer(f, lineterminator='\n')
        salida.writerow('x,j,y,d,z,w,p'.split(','))
        for x in range(2, op.hasta+1):
            for j, w, z, a in corto(x, op.plazo):
                # Si ya perdió altura, el sitio mismo da precio mayor.
                # En ese caso también tiene un dueño calculado por encima
                # de uno o a precio uno, pues este primer descenso es real.
                y, d, p, c = altos[z]
                u, i, v = fisicos[z]
                gana = (a << d) < (c << j) or ((a << d) == (c << j) and y < x)
                assert gana == (u < x)
                if gana:
                    assert (y, d, p) == (u, i, v)
                    salida.writerow([x, j, u, i, z, w, v])
                    break
                assert a >= 1 << j


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--plazo', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    principal(p.parse_args())
