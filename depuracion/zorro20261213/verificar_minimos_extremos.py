"""Segunda vía. Seguir diferencias enteras y reconstruir las dos trayectorias al final."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache
import json
from pathlib import Path

PLAZOS = {7: 23, 1: 26, 0: 34, 6: 34, 3: 42}


def recorrer(z, l):
    unos = 0
    firme = True
    for i in range(l):
        if z%2:
            unos += 1
            z = 3*z+1
        z //= 2
        if 8*3**unos < 9 << (i+1):
            firme = False
    return z, unos, firme


def visitantes(n, h, p, x, cola=True):
    # Quitar todos los pares consecutivos antes de escoger el próximo impar.
    limite = 9 << h
    pila = [(x, 0, p)]
    while pila:
        y, k, e = pila.pop()
        for j in range(k, h+4-e):
            z = y << (j-k)
            paso = 3**e << j
            if paso <= limite and (z < n or (cola and paso < limite)):
                yield z, j
            if e and z%3 == 2:
                pila.append((((z << 1)-1)//3, j+1, e-1))


@cache
def trayectos(h, w, v, d, L):
    if w == v and d == 0:
        return ((),)
    if abs(w-v) > L-h or h == L:
        return ()
    if 3*abs(d)*2**h > (L-h)*3**max(w, v):
        return ()
    ramas = []
    for u in (0, 1):
        t = (u+d)%2
        a, b = w+u, v+t
        if 3**min(a, b) < 2**(h+1):
            continue
        numerador = d*3**(min(w, v)+u+t)+t*3**a-u*3**b
        nuevo, resto = divmod(numerador, 2*3**min(a, b))
        assert not resto
        for cola in trayectos(h+1, a, b, nuevo, L):
            ramas.append(((u, t),)+cola)
    return tuple(ramas)


def reconstruir(r, c, rama):
    n = r+589824
    for h, (u, t) in enumerate(rama, 16):
        if recorrer(n, h)[0]%2 != u:
            n += 9 << h
        m = (8*n+c)//9
        assert recorrer(n, h)[0]%2 == u and recorrer(m, h+3)[0]%2 == t
    h = 16+len(rama)
    x, w, _ = recorrer(n, h)
    y, p, firme = recorrer(m, h+3)
    assert x == y and w+2 == p and firme and n > m > 0
    a = True
    for i in range(17, h):
        z, v, _ = recorrer(n, i)
        if list(visitantes(n, i, v+2, z)):
            a = False
    y, s, _ = recorrer(m, h+2)
    b = list(visitantes(n, h-1, s, y)) == [(m, h+2)]
    unicos = list(visitantes(n, h, w+2, x))
    assert (a and b) == (unicos == [(m, h+3)])
    if a and b:
        assert 378 <= n < 9 << h
        assert (n+9*2**h)%589824 == r
    else:
        assert any(j < h+3 for z, j in unicos)
    return [r%9, c, h, n, m, x, w, int(a), int(b)]


def verificar(ruta, pendientes):
    bases = json.loads(pendientes.read_text())
    assert len(set(bases)) == len(bases) == 6800
    assert Counter(r%9 for r in bases) == {r: 1360 for r in PLAZOS}
    hojas = []
    for r in sorted(bases):
        L = PLAZOS[r%9]
        x, w, _ = recorrer(r, 16)
        assert not list(visitantes(r, 16, w+2, x))
        if r < 378:
            hallados = []
            for h in range(43):
                z, u, _ = recorrer(r, h)
                hallados = list(visitantes(r, h, u+2, z, False))
                if hallados:
                    assert min(j for m, j in hallados) < h+3
                    break
            print('Origen, primer corte o 42, visitantes', r, h, hallados)
        n = r+589824
        # Sin reducir de antemano los residuos del término módulo cuatro.
        for c in range(-120, 121):
            if (8*r+c)%9 or not -8*L-17 <= 3*c <= 8*L:
                continue
            m = (8*n+c)//9
            y, f, firme = recorrer(m, 19)
            if not firme or list(visitantes(n, 16, f, y)) != [(m, 19)]:
                continue
            v = f-2
            d = y*3**max(0, w-v)-(x+3**(w+2))*3**max(0, v-w)
            for rama in trayectos(16, w, v, d, L):
                hojas.append(reconstruir(r, c, rama))
    assert sorted(hojas) == list(map(json.loads, (ruta/'minimos_extremos_20261215.jsonl').read_text().splitlines()))
    tabla = {(d, h): Counter((a, b) for r, _, i, *_, a, b in hojas if (r, i) == (d, h))
             for d, _, h, *_ in hojas}
    for fila in map(json.loads, (ruta/'cruce_minimos_extremos_20261215.jsonl').read_text().splitlines()):
        c = tabla.pop((fila['indice'], fila['plazo']))
        assert sum(c.values()) == fila['total'] and c[1, 1] == fila['ambas']
        assert c[1, 0]+c[1, 1] == fila['formula'] and c[0, 1]+c[1, 1] == fila['copa']
    assert not tabla
    print('Parejas comprobadas', len(hojas))
    print('Primeros cortes, términos y clases', sorted(Counter(
        (d, h, c) for d, c, h, *_, a, b in hojas if a and b).items()))
    print('Coinciden las trayectorias reconstruidas y los cruces.')


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--ruta', required=True, type=Path)
    parser.add_argument('--pendientes', required=True, type=Path)
    args = parser.parse_args()
    verificar(args.ruta, args.pendientes)
