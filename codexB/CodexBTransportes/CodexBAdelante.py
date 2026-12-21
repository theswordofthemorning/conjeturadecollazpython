"""Codex B. Segundo cálculo del umbral por estados hacia adelante.
No importa el programa inverso. Opera con enteros.
"""
import argparse
from collections import Counter
from functools import lru_cache
from pathlib import Path

M = 589824


def paridades(a, pasos, precio=0, divisor=1):
    peso = 0
    for i in range(pasos):
        impar = a & 1
        peso += impar
        a = ((1+2*impar)*a+impar) >> 1
        if precio and divisor << (i+1) > precio*3**peso:
            return None, None
    return a, pasos-peso


def inicios(x, B):
    X, c = paridades(x, 16)
    for e, P, Q, k in [(1, 2, 3, 17), (2, 8, 9, 19)]:
        a = B-c-e+1
        if a < 0:
            continue
        # s = Q(y+1) - P(x+1), sin redondear los extremos.
        for s in range(-P*B//2, P*(B-e+1)//2+1):
            y, resto = divmod(P*(x+1)+s, Q)
            if resto or y & 1:
                continue
            y -= 1
            Y, f = paridades(y, k, P, Q)
            if Y is None or f > B:
                continue
            b = B-f
            # Se conserva la diferencia sin cancelar la potencia común.
            D = 3**b*(X+1)-3**a*(Y+1)
            h = 3**min(a, b)
            assert D % h == 0
            yield (x, e, y, a-b, D//h, c, f), (a, b, D)


@lru_cache(None)
def caminos(a, b, D):
    """La estrella es un número arbitrario de unos comunes, incluido cero."""
    if a == b and D == 0:
        return ('',)
    posibilidades = []
    for u in (0, 1):
        v = (u+D) & 1
        if D == 0 and u == 1:
            assert v
            continue
        p, q = a+u-1, b+v-1
        if p < 0 or q < 0:
            continue
        z = 3**(u+v)*D
        assert z % 3 == 0
        z = z//3+(1-u)*3**q-(1-v)*3**p
        assert z % 2 == 0 and (z//2) % 3**min(p, q) == 0
        for cola in caminos(p, q, z//2):
            posibilidades.append(('*' if D == 0 else '')+str(u)+cola)
    return tuple(posibilidades)


def visita(x, z, j, w, B):
    """Cálculo de precio en el destino, incluidos los empates favorables."""
    paso = 9 << j
    # Una rama es (sitio, coeficiente de la subfamilia, pares, impares disponibles).
    cola = [(z, 9*3**w, 0, w+2)]
    while cola:
        y, m, c, p = cola.pop()
        if m < paso or (m == paso and y < x):
            yield c, y
            continue
        if (m << p) > paso*3**p:
            continue
        if p and y % 3 == 2:
            cola.append((2*y//3, 2*m//3, c, p-1))
        if c < B:
            cola.append((2*y, 2*m, c+1, p))


def orden(filas):
    tope = [(3**q, (3**q).bit_length()) for q in range(390)]
    assert all(200*n < 199 << k for n, k in tope if k <= 389)
    assert 200*39001 > 199*(39001+195)
    r = 0
    ct = Counter()
    for x in filas:
        z = x
        w = 0
        for j in range(390):
            if j >= 16:
                if j == 16:
                    assert next(visita(x, z, j, w, j+1-w), None) is None
                if x >= 39000:
                    break
                # Primera fecha de precio por presupuesto B=0,...,8.
                for c, y in visita(x, z, j, w, 8):
                    if y < x:
                        ct[c] += 1
                    else:
                        raise AssertionError((x, j, c, y))
                if (1 << j) > 3**w:
                    r += 1
                    break
            b = z & 1
            z = (z+2*b*z+b) >> 1
            w += b
    assert r == 441
    print('Orden en los representantes pequeños', r, 'visitas comprobadas', sum(ct.values()))


def principal(filas, salida):
    tabla = []
    soluciones = []
    for x in filas:
        for fila, inicial in inicios(x, 8):
            tabla.append(fila)
            for palabra in caminos(*inicial):
                soluciones.append((fila, palabra))
    assert len(tabla) == 1390
    assert soluciones == [((208639, 2, 185455, 2, 12, 3, 6), '0000')]
    print('Inicios', len(tabla), 'estados', caminos.cache_info().currsize)
    print('Caminos que llegan si se olvida el piso posterior', soluciones)
    if salida:
        salida.write_text(''.join(' '.join(map(str, r))+'\n' for r in sorted(tabla)))
    for t in range(16):
        x, y = 208639+M*t, 185455+(t << 19)
        X, c = paridades(x, 20)
        if c == 7:
            assert t == 6 and X == paridades(y, 23)[0]
            assert paridades(y, 21, 8, 9) == (None, None)
            assert paridades(y, 20, 8, 9)[0] is not None
    orden(filas)


if __name__ == '__main__':
    assert __debug__
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('padres', type=Path)
    p.add_argument('--tabla', type=Path)
    args = p.parse_args()
    datos = [int(l.split()[0]) for l in args.padres.read_text().splitlines()]
    assert len(set(datos)) == len(datos) == 6800
    principal(datos, args.tabla)
