"""Resumen del contraste y comprobación del borde que pide la reducción de precio."""
from argparse import ArgumentParser
from collections import Counter
from hashlib import sha256
from pathlib import Path
import csv


def resumen(op):
    with op.tabla.open(newline='') as f:
        consultas = csv.DictReader(f)
        frecuencias = Counter()
        jmax = dmax = -1
        for i, fila in enumerate(consultas, 2):
            x, j, y, d, z, w, p = map(int, fila.values())
            assert i == x and 0 < y < x and (3**w << d) <= (3**p << j)
            frecuencias[j] += 1
            if j > jmax:
                jmax, a = j, i
            if d > dmax:
                dmax, b = d, i
        assert sum(frecuencias.values()) == op.hasta-1
    print('Inicios', 2, op.hasta)
    print('Huella', sha256(op.tabla.read_bytes()).hexdigest())
    print('Mayor fecha del inicio y primer caso', jmax, a)
    print('Mayor fecha del dueño y primer caso', dmax, b)
    print('Frecuencias')
    for i, f in sorted(frecuencias.items()):
        print(i, f)
    maximo = 0
    for x in range(op.borde+1, op.borde+op.plazo+1):
        z = x
        a = 1
        for j in range(1, op.plazo+1):
            if z % 2:
                z = (3*z+1)//2
                a *= 3
            else:
                z //= 2
            if a < 1 << j:
                if j > maximo:
                    maximo, caso = j, x
                break
        else:
            raise RuntimeError('Quedó un origen del borde')
    print('Borde, mayor salida y primer caso', op.borde+1, op.borde+op.plazo, maximo, caso)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--tabla', required=True, type=Path)
    for c in ('hasta', 'borde', 'plazo'):
        p.add_argument('--'+c, required=True, type=int)
    resumen(p.parse_args())
