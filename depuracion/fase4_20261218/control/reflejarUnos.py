"""Inversión de T frente al avance de (3m-1)/2 al final de una racha."""
from argparse import ArgumentParser
from csv import writer
from pathlib import Path


def refleja(n):
    # Cada paso par consume un factor 2, cada impar aumenta o mantiene m.
    for m in range(1, 2**n+1):
        z = m
        h = 0
        for _ in range(n):
            if z % 2:
                z = (3*z-1)//2
            else:
                z //= 2
                h += 1
        if z == 1:
            assert 1 <= m <= 2**h and (not h or m > 1)
            yield h, m


def hacia_atras(n, a):
    z = a*2**n-1
    capa = [(a*3**n-1, 0)]
    for _ in range(n):
        nueva = []
        for v, h in capa:
            nueva.append((2*v, h+1))
            if v % 3 == 2:
                nueva.append(((2*v-1)//3, h))
        capa = nueva
    for v, h in capa:
        yield h, 3**h*(z+1)-v


def ejecutar(hasta, salida):
    with salida.open('w', newline='', encoding='utf-8') as f:
        datos = writer(f, lineterminator='\n')
        datos.writerow('n pares_h_m maximo_m sin_pares un_par'.split())
        for n in range(hasta+1):
            pares = sorted(refleja(n))
            assert len(pares) == len(set(pares))
            for a in (1, 2, 3, 12, 3**16+2):
                assert pares == sorted(hacia_atras(n, a))
            datos.writerow([n, len(pares), max(m for h, m in pares),
                            sum(h == 0 for h, m in pares), sum(h == 1 for h, m in pares)])


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--salida', type=Path, required=True)
    op = p.parse_args()
    ejecutar(op.hasta, op.salida)
