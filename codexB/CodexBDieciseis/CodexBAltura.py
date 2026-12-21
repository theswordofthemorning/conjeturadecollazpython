"""Codex B. Recuento exacto del primer cruce de altura. Una casilla por palabra de 373 bits."""
from collections import Counter
from csv import writer
from decimal import Decimal, getcontext
from pathlib import Path
from sys import argv

getcontext().prec = 50
PISO = [4961*j//7863 for j in range(390)]
assert all(3**a <= 2**j < 3**(a+1) for j, a in enumerate(PISO))


def avanzar(q, w, estricto):
    pendientes = Counter({w: 1})
    salen = 0
    for j in range(17, 390):
        siguientes = Counter()
        for p, n in pendientes.items():
            for u in (p, p+1):
                if u > PISO[j]+q:
                    salen += n << (389-j)
                elif not estricto or u > PISO[j]:
                    siguientes[u] += n
        pendientes = siguientes
    if not estricto:
        assert sum(pendientes.values())+salen == 2**373
    return salen


def volver(q, estricto):
    # Usar sólo comparaciones de potencias. Las posiciones de abajo
    # pueden no estar en la tabla si su salida ya es imposible.
    s = [0]*391
    tres = [3**k for k in range(390)]
    for j in range(389, 15, -1):
        dos = 2**j
        alto = 3**q*dos
        for p in range(j+1):
            if tres[p] > alto:
                s[p] = 1 << (389-j)
            elif estricto and tres[p] <= dos:
                s[p] = 0
            else:
                s[p] += s[p+1]
    return s[11:17]


def generar(d):
    with d.open('w') as f:
        g = writer(f,lineterminator='\n')
        g.writerow('ancho peso todas con_piso sobre_mil_millones'.split())
        for q in (20, 24, 28, 30, 32, 34, 35, 36, 38, 40, 42):
            u = volver(q, False)
            v = volver(q, True)
            for w, a, b in zip(range(11, 17), u, v, strict=True):
                assert a == avanzar(q, w, False)
                assert b == avanzar(q, w, True)
                assert 0 < b <= a and 3**q*65536*a <= 3**w << 373
                ppb = f'{Decimal(a*10**9)/(1 << 373):.18f}'
                g.writerow((q,w,a,b,ppb))
                if q == 36 and w == 16:
                    print('Ancho',q,'peso',w,'todas',ppb)
                    print('Con piso',f'{Decimal(b*10**9)/(1 << 373):.18f}')
                    assert a*10**18 < 4377 << 373
            assert u == sorted(u) and v == sorted(v)


if __name__ == '__main__':
    if not __debug__:
        raise ValueError('Se requieren controles')
    generar(Path(argv[1]))
