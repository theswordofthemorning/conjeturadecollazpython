"""Cotejo de los tres censos y reconstrucción local por preimágenes."""
from argparse import ArgumentParser
from pathlib import Path
import re

from control_coste_acceso import avance, preimagenes


def grupos(ruta, longitud):
    filas = ruta.read_text(encoding='utf-8').splitlines()
    assert filas and len(filas) % longitud == 0
    for i in range(0, len(filas), longitud):
        yield [list(map(int, re.findall(r'\d+', l))) for l in filas[i:i+longitud]]


def comparar(censo, grafo, orden):
    directas = {}
    for a, b, c, d, e, _ in grupos(censo, 6):
        h, H, n, previos = a
        assert n == 2**h == sum(e) and e[0] == previos+b[-1]+sum(c)
        directas[h, H] = [previos, b[-1], *c, *d]
    totales = {}
    for a, b, c, d in grupos(grafo, 4):
        h, H, sitios, n = a
        assert n == 2**h and n == d[0]+d[1] and c[0]+c[1]-c[2] == c[3]
        assert c[3] == d[0]
        if (h, H) in directas:
            assert b == directas.pop((h, H))
        totales[h, H] = [sitios, *c[:3], d[4], d[1], d[2]]
    assert not directas
    for a, b in grupos(orden, 2):
        h, H = a[:2]
        assert totales.pop((h, H)) == [*a[2:], sum(b[:3])]
        assert a[-1] == sum(b)
        print(h, H, 'coinciden', a[-1], 'pendientes')
    assert not totales


def prefijo(z, H):
    sitios = [z]
    for _ in range(H):
        sitios.append(avance(sitios[-1]))
    return sitios


def contacto(k, h, a):
    x = 9*k+2
    def corte(z):
        return next(((i, b) for i, b in enumerate(prefijo(z, h)) if 12*(b+1) <= x), None)
    visitas = []
    for i, z in enumerate(prefijo(a, h)):
        nivel = [z]
        for j in range(h+1):
            for u in nivel:
                for m, r in ((9, 2), (81, 20)):
                    l, resto = divmod(u, m)
                    if resto == r and l < k:
                        otro = 81*l+20 if m == 9 else 9*l+2
                        visitas.append((i+j, i, j, z, u, l, otro, corte(otro)))
            if j < h:
                nivel = [t for b in nivel for t in preimagenes(b)]
    print(k, h, a, corte(a), len(visitas), min(visitas, default=None))
    return visitas


def testigos():
    print('k H lado corte contactos mínimo(total i j sitio extremo l opuesto corte_opuesto)')
    for k, h in ((1048582, 20), (1048579, 24), (1156437, 20)):
        a = contacto(k, h, 9*k+2)
        b = contacto(k, h, 81*k+20)
        if k == 1048582:
            assert min(b) == (11, 11, 0, 30233270, 30233270, 373250, 3359252, (4, 629860))
        else:
            assert not b
        if k == 1156437:
            assert len(a) == 1 and a[0][5] == 760581


if __name__ == '__main__':
    p = ArgumentParser()
    for opcion in ('censo', 'grafo', 'orden'):
        p.add_argument('--'+opcion, type=Path, required=True)
    if not __debug__:
        p.error('Activar comprobaciones.')
    comparar(**vars(p.parse_args()))
    testigos()
