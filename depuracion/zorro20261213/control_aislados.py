"""Reconstruir los candidatos de cada franja y buscar contactos hacia atrás."""
from argparse import ArgumentParser

from control_coste_acceso import avance, preimagenes


def testigo(h, H):
    r = 2
    while 21*2**H >= 52*3**(r+4):
        r += 1
    q = 3**r
    assert 64*q < 2**H
    k0 = q*((-21*pow(81*q, -1, 2**H)) % 2**H)
    k = 2**h+(k0-2**h) % (q*2**H)
    assert 2**h <= k < 2**(h+1) and k % q == 0 and (81*k+21) % 2**H == 0
    return k, r


def contar(k, H):
    y = 81*k+20
    z, visitas = y, 0
    for i in range(H+1):
        assert z >= y
        nivel = [z]
        for j in range(H+1):
            visitas += len(nivel)
            for b in nivel:
                assert b % 9 != 2 or b > 9*k+2
                assert b % 81 != 20 or b >= y
            if j < H:
                nivel = [t for u in nivel for t in preimagenes(u)]
        z = avance(z)
    return visitas


def probar(hasta, grandes):
    print('h H r k visitas_con_multiplicidad')
    for H in [*range(10, hasta+1), *grandes]:
        h = 2*H-6
        k, r = testigo(h, H)
        print(h, H, r, k, contar(k, H) if H <= hasta else '-')


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--grandes', type=int, nargs='*', default=[])
    a = p.parse_args()
    if not __debug__ or a.hasta < 10 or any(t <= a.hasta for t in a.grandes):
        p.error('Usar comprobaciones activas, hasta ≥10 y relojes extra superiores al tope.')
    probar(**vars(a))
