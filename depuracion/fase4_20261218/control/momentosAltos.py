"""Contraste de los momentos por dos recorridos independientes y palabras cortas."""
from argparse import ArgumentParser
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inicioDesdeCero import leer, escribir
from momentoDirecto import literal


def avanzar(l, s, h, k):
    # N -> 3N+2^i para un impar, leer toda la ruta desde su entrada.
    coef = [[comb(a, b)*3**b for b in range(a+1)] for a in range(k+1)]
    previo = {1: [1]*(k+1)}
    if 3**s > 1 << (l+h):
        return [0]*(k+1)
    for i in range(1, l):
        nuevo = {}
        for w, v in previo.items():
            if s-w <= l-i-1 and 3**(s-w) <= 1 << (l-i-1+h):
                nuevo[w] = [x+y for x, y in zip(nuevo.get(w, [0]*(k+1)), v)]
            if w < s and 3**(s-w-1) <= 1 << (l-i-1+h):
                u = nuevo.setdefault(w+1, [0]*(k+1))
                for a in range(k+1):
                    t = 0
                    for b, c in enumerate(coef[a]):
                        t = (t << i)+c*v[b]
                    u[a] += t
        previo = nuevo
    return previo.get(s, [0]*(k+1))


def retroceder(tope, s, h, k):
    # Contar todas las longitudes en simultáneo. Una entrada impar
    # al principio actúa por N -> 2N+3^w sobre el numerador de su cola.
    pesos = [[[comb(a, b) * pow(3, w*(a-b)) << b for b in range(a+1)]
              for a in range(k+1)] for w in range(s)]
    tabla = {0: [1]+[0]*k}
    finales = {}
    for i in range(1, tope+1):
        cola = {}
        for w in range(max(0, s+i-tope), min(i, s)+1):
            vec = [x << a for a, x in enumerate(tabla.get(w, [0]*(k+1)))]
            if 3**w <= 2**(h+i) and w-1 in tabla:
                for a, fila in enumerate(pesos[w-1]):
                    vec[a] += sum(x*c for x, c in zip(tabla[w-1], fila))
            if w == s:
                finales[i] = vec
            elif vec[0]:
                cola[w] = vec
        tabla = cola
    return finales


def contrastar(op):
    datos = leer(op.momentos)
    filas = []
    for m, e in sorted({(r['m'], r['E']) for r in datos}):
        grupo = [r for r in datos if r['m'] == m and r['E'] == e]
        s = grupo[0]['s']
        h = op.umbral+e
        k = op.orden
        vuelta = retroceder(max(r['largo'] for r in grupo), s, h, k)
        for r in grupo:
            l = r['largo']
            v = avanzar(l, s, h, k)
            assert v == vuelta[l] and v[:3] == [r[t] for t in ('cantidad', 'suma', 'cuadrados')]
            if l <= op.literal:
                assert tuple(v) == literal(l, s, h, k)
            assert all(v[i]**2 <= v[i-1]*v[i+1] for i in range(1, k))
            filas.append((m, e, r['j'], *v[3:]))
    escribir(op.salida, 'm E j '+' '.join('potencia'+str(i) for i in range(3, k+1)), filas)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    for nombre in ('momentos', 'salida'):
        p.add_argument('--'+nombre, type=Path, required=True)
    for nombre in ('umbral', 'orden', 'literal'):
        p.add_argument('--'+nombre, type=int, required=True)
    contrastar(p.parse_args())
