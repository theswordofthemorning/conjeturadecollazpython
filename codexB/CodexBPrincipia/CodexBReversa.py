"""Codex B. Invertir primero el recorrido negativo y luego el positivo."""
from argparse import ArgumentParser


def reflejos(cota):
    capa = [(1, 0)]
    for k in range(cota-1):
        yield k, capa
        proxima = []
        for v, l in capa:
            x, t = 2*v, l+1
            proxima.append((x, t))
            while x % 3 == 1:
                x, t = (2*x+1)//3, t+1
                assert x > 1
                proxima.append((x, t))
        capa = proxima


def positiva(x, faltan, sobrantes):
    if x % 3 == 0:
        return
    while sobrantes >= 0:
        if x % 3 == 2:
            y = (2*x-1)//3
            if faltan == 1:
                yield sobrantes, y
            else:
                yield from positiva(y, faltan-1, sobrantes)
        x *= 2
        sobrantes -= 1


def verificar(cota):
    filas = []
    for k, capa in reflejos(cota):
        for m, l in capa:
            assert 1 <= m <= 2**k
            for a in [0, 1, 3, 6, 7]:
                c = (a+1)*3**k-m
                if not c:
                    continue
                for s, b in positiva(c, k+2, cota-2-k):
                    q = cota-s
                    assert b % 2 and 9*(b+1) <= (a+1)*2**q
                    filas.append((a, q, b, k, m, l))
    for f in sorted(filas):
        print(*f)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--corte', type=int, required=True, choices=range(4, 31))
    if not __debug__:
        p.error('se necesitan las comprobaciones')
    verificar(p.parse_args().corte)
