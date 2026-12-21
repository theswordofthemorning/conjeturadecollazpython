"""Segundo momento por avance desde el primer impar de la palabra."""
from argparse import ArgumentParser
from csv import writer
from pathlib import Path


def contar(l, s, c):
    potencias = [3**i for i in range(s+1)]
    if potencias[s] > (1 << (l+c)):
        return 0, 0, 0
    # La primera entrada debe ser impar para parar exactamente
    # en el impar inverso s. Numerador de la traslación tras i bits.
    previos = {1: (1, 1, 1)}
    for i in range(1, l):
        nuevos = {}
        for k in range(max(1, s-l+i+1), min(i+1, s)+1):
            if potencias[s-k] > (1 << (l-i-1+c)):
                continue
            n, t, u = previos.get(k, (0, 0, 0))
            a, b, d = previos.get(k-1, (0, 0, 0))
            if a+n:
                nuevos[k] = n+a, t+3*b+(a << i), u+9*d+((6*b) << i)+(a << (2*i))
        previos = nuevos
    return previos.get(s, (0, 0, 0))


def literal(l, s, c, orden=2):
    valores = []
    for z in range(1, 1 << l, 2):
        if z.bit_count() != s:
            continue
        if any(3**(z >> i).bit_count() > (1 << (c+l-i)) for i in range(l)):
            continue
        # Reconstruir el entero de entrada de la palabra y aplicar T.
        a, y, paso = 0, 0, 1
        for i in range(l):
            b = (z >> i) & 1
            if y % 2 != b:
                a += 2**i
                y += paso
            if b:
                paso *= 3
                y = 3*y+1
            y //= 2
        assert paso == 3**s
        valores.append((y << l)-paso*a)
    return tuple(sum(i**k for i in valores) for k in range(orden+1))


def verificar(op):
    with op.salida.open('w', encoding='utf-8', newline='') as f:
        csv = writer(f, lineterminator='\n')
        csv.writerow('m s E j largo cantidad suma cuadrados'.split())
        for m in op.largos:
            s = next(v for v in range(m+1) if (3**v >> m) > 0)
            for e in range(op.desplazamiento+1):
                for j in range(-op.umbral, op.final+1):
                    l = m-e+j
                    if l < s:
                        continue
                    resultado = contar(l, s, op.umbral+e)
                    if l <= op.literal:
                        assert literal(l, s, op.umbral+e) == resultado
                    csv.writerow((m, s, e, j, l, *resultado))


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--salida', type=Path, required=True)
    p.add_argument('--largos', type=int, nargs='+', required=True)
    for campo in ('desplazamiento', 'umbral', 'final', 'literal'):
        p.add_argument('--'+campo, type=int, required=True)
    verificar(p.parse_args())
