"""Primer retorno o fusión sin 00 y sin pendiente inferior a uno para el impar."""
from argparse import ArgumentParser
from collections import defaultdict

from control_reinicios import padres, paso


def estado(nodo):
    x, y, p, q, r = nodo
    if p < q:
        return q-p, y-3**(q-p)*x
    if p > q:
        return p-q, x-3**(p-q)*y
    return 0, abs(x-y)


def hijos(i, nodo):
    # Levantar físicamente el par al fijar una cifra más del origen.
    x, y, p, q, r = nodo
    for bit in (0, 1):
        u, v = x+bit*3**p, y+bit*3**q
        if u % 2 or v % 2:
            yield paso(u), paso(v), p+u%2, q+v%2, r+(bit << i)


def buscar(corte, hasta):
    frente = defaultdict(list)
    soluciones = {0: [], 1: []}

    def avanzar(i, nodo):
        if 3**nodo[2] < 1 << i:
            return
        k, c = estado(nodo)
        if k == 0 and c <= 1:
            soluciones[c].append((i, nodo))
        elif i+k <= hasta:
            if i == corte:
                frente[k, c].append(nodo)
            else:
                for hijo in hijos(i, nodo):
                    avanzar(i+1, hijo)

    avanzar(2, (8, 1, 2, 0, 3))
    print('Corte, estados y prefijos', corte, len(frente), sum(map(len, frente.values())))
    camino = []

    def unir(j, nodo):
        i = corte+len(camino)-j
        if 3**nodo[2] < 1 << i:
            return
        if j == 0:
            soluciones[camino[0][1]].append((i, nodo))
            return
        for hijo in hijos(i, nodo):
            if estado(hijo) == camino[j-1]:
                unir(j-1, hijo)

    def retroceder(e):
        for nodo in frente.get(e, ()):
            unir(len(camino), nodo)
        if len(camino) == hasta-corte:
            return
        camino.append(e)
        # En (0,0) los dos signos de la diferencia producen el mismo padre.
        opciones = padres(*e) if e != (0, 0) else [(1, 1)]
        for k, c in opciones:
            if (k and c % 3 == 0) or (k == 0 and c <= 1):
                continue
            retroceder((k, c))
        camino.pop()

    for fin in (1, 0):
        retroceder((0, fin))
        filas = soluciones[fin]
        filas.sort()
        assert len({(i, nodo[-1]) for i, nodo in filas}) == len(filas)
        for i, (x, y, p, q, r) in filas:
            assert p == q and abs(x-y) == fin and r < 1 << i
    return soluciones


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--cortes', type=int, nargs='+', required=True)
    parser.add_argument('--hasta', type=int, required=True)
    args = parser.parse_args()
    if not all(2 <= c < args.hasta for c in args.cortes):
        parser.error('El corte debe estar entre dos y el último paso excluido')
    previas = None
    for c in args.cortes:
        datos = buscar(c, args.hasta)
        if previas is not None:
            assert previas == datos
        previas = datos
    for fin, nombre in [(1, 'Retornos'), (0, 'Fusiones')]:
        print(nombre, [(h, sum(i == h for i, n in datos[fin])) for h in range(2, args.hasta+1)
                       if any(i == h for i, n in datos[fin])])
        for h, (x, y, p, q, r) in datos[fin][:2]:
            print('h r peso x y', h, r, p, x, y)
