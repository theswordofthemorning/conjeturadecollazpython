"""Cotejo afín sin la poda por altura del certificado Lean."""
from argparse import ArgumentParser
from math import gcd

from control_coste_acceso import avance


def excluir(k, p, a, b):
    # Buscar parámetros n≥0 con a+b*n extremo de índice prohibido.
    for m, r in ((9, 2), (81, 20)):
        g = gcd(m, b)
        if (a-r) % g:
            continue
        u = (r-a)//g*pow(b//g, -1, m//g) % (m//g)
        assert b >= m*p and a+b*u >= m*(k+p*u)+r+(m == 9)


def comprobar(base, bits, cifras, H):
    paso = 2**bits*3**cifras
    z, f = 81*base+20, 81*paso
    nodos, particiones = 0, 0
    for i in range(H+1):
        assert 12*(z+1) > 9*base+2 and 12*f >= 9*paso
        nivel = [(base, paso, z, f)]
        for j in range(H+1):
            nodos += len(nivel)
            hijos = []
            for k, p, a, b in nivel:
                excluir(k, p, a, b)
                if j == H:
                    continue
                hijos.append((k, p, 2*a, 2*b))
                if b % 3:
                    u = (2-a)*pow(b, -1, 3) % 3
                    hijos.append((k+p*u, 3*p, (2*(a+b*u)-1)//3, 2*b))
                    particiones += 1
                elif a % 3 == 2:
                    hijos.append((k, p, (2*a-1)//3, 2*b//3))
            nivel = hijos
        if i < H:
            assert f % 2 == 0
            z, f = avance(z), (1+2*(z % 2))*f//2
    print('H bits cifras nodos particiones', H, bits, cifras, nodos, particiones)


def iterar(x, t):
    for _ in range(t):
        x = avance(x)
    return x


def testigos(base):
    for u in (0, 1, 3**8, 3**14, 10**30):
        k = base+2**37*u
        l = 567512+64*3**19*u
        x = 9*k+2
        assert l < k
        assert iterar(81*k+20, 34) == iterar(81*l+20, 3) == 17238185+648*3**20*u
        for z, i in ((x, 12), (9*l+2, 6)):
            assert 12*(iterar(z, i)+1) <= x
    print('bits cifras u k l fecha sitio')
    for h, c, u, l, j in ((24, 7, 130, 4182870943803, 22),
                           (37, 13, 2627, 472704494379613647867, 33)):
        k = base+2**h*3**c*u
        assert l < k and iterar(81*l+20, j) == 81*k+20
        print(h, c, u, k, l, j, 81*k+20)


if __name__ == '__main__':
    p = ArgumentParser()
    p.add_argument('--base', type=int, required=True)
    p.add_argument('--plazos', type=int, nargs='+', choices=[24, 33], required=True)
    a = p.parse_args()
    if not __debug__ or a.base != 1048579:
        p.error('Usar comprobaciones activas y la base 1048579 de los certificados.')
    testigos(a.base)
    for H in a.plazos:
        comprobar(a.base, 24 if H == 24 else 37, 8 if H == 24 else 14, H)
