"""Comparar cada origen y cada reloj, también con cero pasos y antes del umbral."""
from argparse import ArgumentParser
from collections import Counter
from functools import cache

from control_rama_impar import inversas
from verificar_bloques import avanza


@cache
def umbral(B, E):
    E = max(0, E-1)
    d = 1
    while 3**d <= 2**d*3**(B+1+E):
        d += 1
    return E+d


def origen(r, H, y, w, s, h, resto):
    escala = 1 << (s+h)
    q = (resto+1)*pow(3, -s, 1 << h)%(1 << h)
    t = ((q << s)-y-1)*pow(3**w, -1, escala)%escala
    n = r+(t << H)
    X, W = avanza(n, H)
    a, bit = divmod(X+1, 1 << s)
    x, v = avanza(n, H+s)
    assert not bit and W == w and v == w+s and x+1 == 3**s*a and x%(1 << h) == resto
    return n, x, a


def probar(r, H, h, resto, s):
    y, w = avanza(r, H)
    n, x, q = origen(r, H, y, w, s, h, resto)
    z, u = avanza(x, h)
    E = h-u
    B = H-w
    completos = set(inversas(z, w+2+s+u, H+s+h))
    reconstruidos = set()
    for L in range(max(0, s-E), s+B+2):
        v = 3**L*q-1
        if v == 0 or avanza(v, h) != (z, s+u-L):
            continue
        for m, j, D in inversas(v, w+2+L, H+s):
            reconstruidos.add((m, j+h, D << h))
    assert reconstruidos <= completos
    faltan = completos-reconstruidos
    if s >= umbral(B, E):
        assert not faltan
    return n, x, q, completos, faltan


def control(inicial, final):
    cuentas = Counter()
    ejemplo = None
    for H in range(inicial+1):
        for r in range(1, (1 << H)+1):
            B = H-avanza(r, H)[1]
            for h in range(final+1):
                for resto in range(1 << h):
                    E = h-avanza(resto, h)[1]
                    corte = umbral(B, E)
                    for s in sorted({1, corte-1, corte}):
                        n, x, q, todos, faltan = probar(r, H, h, resto, s)
                        if s == corte:
                            cuentas['clases'] += 1
                            cuentas['visitas'] += len(todos)
                            cuentas['con menor'] += int(any(m < n for m, _, _ in todos))
                            cuentas['racha prolongable'] += int(q%2 == 0)
                        elif s == corte-1:
                            cuentas['fallos una antes'] += int(bool(faltan))
                        if faltan and not any(m < n for m, _, _ in todos-faltan):
                            menores = sorted(v for v in faltan if v[0] < n)
                            if menores and ejemplo is None and x%2 == 0:
                                ejemplo = H, B, s, h, E, n, x, menores[0]
    print('Cortes hasta H y h', inicial, final)
    print('Visitas con pendiente admisible en el umbral', dict(cuentas))
    print('Ejemplo fuera de hipótesis, H B s h E n x y visita', ejemplo)
    for B in (0, 1, 5, 7):
        print('B y umbrales para E de 0 a 6, 10 y 20', B, [umbral(B, E) for E in (*range(7), 10, 20)])


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--inicial', type=int, required=True)
    parser.add_argument('--final', type=int, required=True)
    args = parser.parse_args()
    control(args.inicial, args.final)
