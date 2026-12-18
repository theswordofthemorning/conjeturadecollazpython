"""Controles enteros de la demora de la primera hoja de código inferior."""
import argparse
import json
from collections import Counter
from math import comb
from pathlib import Path

from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir, factor, hojas, paso
from reloj_terminales import recorrido


def ventanas(limite):
    estados = [(0, 0)]
    for i in range(limite+1):
        vistos = set(estados)
        exigir(len(vistos) == 2**i, i)
        malas = Counter()
        for w, c in vistos:
            exigir(c+2**i <= 3**w*2**(i-w), (i, w, c))
            b = 4*c+2**i
            exigir(b != 28*3**w and abs(b-28*3**w) < 33*3**i, (i, w, c))
            if b % 3**w == 0:
                malas[w] += 1
        exigir(all(k <= 4*2**(i-w) for w, k in malas.items()), (i, malas))
        if i <= 5 or i == limite:
            print('ventana', i, len(vistos), sum(malas.values()), sorted(malas.items()))
        if i < limite:
            estados.extend([(w+1, 3*c+2**i) for w, c in estados])


def puentes(n):
    w = 0
    while 3**w < 2**n:
        w += 1
    cola = [(0, 0, 0)]
    while cola:
        i, j, c = cola.pop()
        if i == n:
            yield w, c
            continue
        if j < w:
            cola.append((i+1, j+1, 3*c+2**i))
        if n-i > w-j and 3**j >= 2**(i+1):
            cola.append((i+1, j, c))


def origen(k, n, w, c):
    d = 3*k+3
    h = d+n+4
    # t≡9·8^(-k-1) módulo 27. El T final vale 11 módulo 16.
    modulo = 2**(n+4)
    y = (11*2**n-c)*pow(3**w, -1, modulo)
    t = (y+7)*pow(27*9**k, -1, modulo) % modulo
    t += modulo*((9*pow(8**(k+1), -1, 27)-t)*pow(modulo, -1, 27) % 27)
    p = (8**(k+1)*t-9)//27
    exigir(0 < p < 2**h and p % 8 == 5, (k, n, w, c, p))
    return p+2**h


def comprobar(k, n):
    d, H = 3*k+3, 3*k+3+n
    cuenta = Counter()
    ejemplo = {}
    for w, c in puentes(n):
        p = origen(k, n, w, c)
        x, v = 81*p+20, 2*p+1
        y, nuevos = x, set()
        a, b = 0, 0
        seguro = True
        for j in range(H+5):
            if j == d:
                exigir((y+7) % 3**(2*k+5) == 0, (k, n, p))
            if d <= j < H:
                if y % 2:
                    b = 3*b+2**(j-d)
                    a += 1
                exigir(3**a >= 2**(j-d+1), (p, j, y))
            if j == H:
                exigir(y % 16 == 11 and (a, b) == (w, c), (p, y, H))
            if j <= H:
                nuevos.update(hojas(y))
            if j >= d and y % 27 == 20:
                r = factor(4*y+1, 3)[0]-1
                s = (4*y+1)*2**r//3**(r+1)-1
                exigir(s > 1 and hojas(s) == {s}, (p, s))
                if s < 27*v-14:
                    seguro = False
            y = paso(y)
        lista = set(recorrido(x, H)[0])
        exigir(nuevos == lista, (k, n, p))
        falla = min(map(marca, lista)) >= v
        exigir(not seguro or falla, (k, n, p))
        cuenta[seguro, falla] += 1
        ejemplo.setdefault((seguro, falla), p)
    exigir(sum(cuenta.values())*max(n, 1) >= comb(n, w), n)
    print('bloques', k, n, H, H+4, sum(cuenta.values()), cuenta[True, True],
          cuenta[False, True], cuenta[False, False], ejemplo, flush=True)


def barrera(h, H):
    # Número de palabras admitidas por la cota necesaria en cada prefijo.
    tabla = Counter({(3, 3): 1, (3, 2): 2})
    if H < 3:
        return 3*2**(h-3)
    for j in range(4, H+1):
        siguiente = Counter()
        for (_, i), cuantos in tabla.items():
            for w in (i, i+1):
                if 28*3**w > 2**j:
                    siguiente[j, w] += cuantos
        tabla = siguiente
    return sum(tabla.values())*2**(h-H)


def corte(h, archivo):
    cuentas = Counter()
    for p in range(2**h, 2**(h+1)):
        if not elegido(2*p+1):
            continue
        x = 81*p+20
        sigue = True
        w = 0
        for j in range(h+1):
            necesario = 28*3**w > 2**j
            sigue &= necesario
            if sigue:
                cuentas[j, 'barrera'] += 1
            if j in (h-4, h):
                falla = all(marca(s) >= 2*p+1 for s in recorrido(81*p+20, j)[0])
                exigir(not falla or sigue, (h, j, p))
                cuentas[j, 'falla'] += int(falla)
            w += x % 2
            x = paso(x)
    for j in range(h+1):
        exigir(cuentas[j, 'barrera'] == barrera(h, j), (h, j))
    for j in (h-4, h):
        f, g = cuentas[j, 'falla'], cuentas[j, 'barrera']
        fila = dict(serie='cola_codigo', fecha='2026-12-17', indice=h, plazo=j,
                    total=3*2**(h-3), formula=f, copa=g, ambas=f)
        print(json.dumps(fila, separators=(',', ':')), file=archivo)
        print('corte', h, j, fila['total'], f, g)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--ventana', type=int, required=True)
    parser.add_argument('--bloques', type=int, nargs='+', required=True)
    parser.add_argument('--largos', type=int, nargs='+', required=True)
    parser.add_argument('--alturas', type=int, nargs='+', required=True)
    parser.add_argument('--salida', type=Path, required=True)
    args = parser.parse_args()
    exigir(args.ventana >= 0 and min(args.bloques) >= 1 and min(args.largos) >= 0
           and min(args.alturas) >= 4, args)
    ventanas(args.ventana)
    for k in args.bloques:
        for n in args.largos:
            comprobar(k, n)
    with args.salida.open('w') as archivo:
        for h in args.alturas:
            corte(h, archivo)
