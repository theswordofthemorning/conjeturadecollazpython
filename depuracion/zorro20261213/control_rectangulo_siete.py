"""Rectángulos en la fila 19 y terminación de las sustituciones por valoración."""
from argparse import ArgumentParser
from collections import Counter
from control_cruce_siete import extremos, omitido
from control_visita_siete import trayectoria


def rectangulo(m):
    return tuple(i*m for i in (8192, 12288, 8748, 13122))


def tres(p):
    b = 0
    while p % 3 == 0:
        p //= 3
        b += 1
    return b


def siguientes(p, d):
    if p % (2*3**(d+8)) == 0:
        return rectangulo(p//13122)[:3]
    if p % 8192 == 0 and p % 3**d:
        return rectangulo(p//8192)[1:]
    return ()


def comprobar(radio):
    for m in range(1, radio+1):
        p = rectangulo(m)
        assert all(not omitido(i-1) for i in p)
        (a, u), (b, v), (c, w), (e, z) = [extremos(i-1) for i in p]
        assert trayectoria(a, 2)[0][-1] == trayectoria(b, 1)[0][-1] == 55296*m-1
        assert trayectoria(c, 2)[0][-1] == trayectoria(e, 1)[0][-1] == 59049*m-1
        assert trayectoria(u, 11)[0][-1] == w
        assert trayectoria(v, 11)[0][-1] == z
    print(f'{radio} rectángulos, cuatro encuentros por rectángulo')


def reducir(tope, d):
    niveles = Counter()
    visitados = set()
    for a in range(1, tope+1):
        for b in range(tope+1):
            p = 2**a * 3**b
            destinos = siguientes(p, d)
            if not destinos:
                assert b < d+8 and (b >= d or a < 13)
                continue
            cola = [(p, 0)]
            vistos = set()
            while cola:
                x, nivel = cola.pop()
                if x in vistos:
                    continue
                vistos.add(x)
                visitados.add(x)
                bx = tres(x)
                hijos = siguientes(x, d)
                if not hijos:
                    assert x % 2 == 0 and bx < d+8 and (bx >= d or x % 8192)
                    assert x*2**(d+7) <= p*3**(d+7)
                    continue
                niveles['bajo' if bx < d else 'alto'] += 1
                assert nivel < abs(b-d)
                for y in hijos:
                    assert y % 2 == 0 and not omitido(y-1)
                    by = tres(y)
                    if bx < d:
                        assert bx < by <= d+7 and y > x
                        assert y*2**(by-bx) <= x*3**(by-bx)
                    else:
                        assert d <= by < bx and y < x
                        assert y*2187 <= x*2048
                    cola.append((y, nivel+1))
    print(f'D={d}, a=1..{tope}, b=0..{tope}, {len(visitados)} sitios en las sustituciones, '
          f'{niveles["bajo"]} pasos de subida y {niveles["alto"]} de bajada con repeticiones')


if __name__ == '__main__':
    opciones = ArgumentParser(description=__doc__)
    opciones.add_argument('--radio', type=int, required=True)
    opciones.add_argument('--tope', type=int, required=True)
    opciones.add_argument('--cortes', type=int, nargs='+', required=True)
    args = opciones.parse_args()
    if min(args.radio, args.tope) < 1 or min(args.cortes) < 0:
        opciones.error('Radio y tope positivos. Cortes no negativos.')
    comprobar(args.radio)
    for corte in args.cortes:
        reducir(args.tope, corte)
