"""Fechas positivas, rachas de 26, dos últimas componentes y cotas de masa."""
import argparse
from collections import Counter
from pathlib import Path

from control_persistencia import cadena, elegido, fin, leer, trayectoria, valor
from control_regreso_total import exigir, factor, paso


def inversas(a):
    yield 2*a
    if fin(a) % 4 == 3:
        yield 2*a+1
    if a % 3 == 1 and a > 1:
        yield (4*a-1)//3
    if a % 2:
        yield paso(a)


def buscar(c, h, H):
    L = 2 << h
    techo = [81*(L-1)+20]
    for _ in range(H):
        techo.append((3*techo[-1]+1)//2)
    pila = [c]
    visto = set()
    nodos = 0
    while pila:
        x = pila.pop()
        if x > techo[-1] or x in visto:
            continue
        visto.add(x)
        pila.extend(inversas(x))
        if x % 3 == 0:
            continue
        tareas = [(x, 0)]
        while tareas:
            a, i = tareas.pop()
            if a > techo[H-i]:
                continue
            nodos += 1
            if (a % 9 == 2 and a//9 < L) or (a % 81 == 20 and a//81 < L):
                return a, i, x, len(visto), nodos
            if i < H:
                tareas.append((a*2, i+1))
                if a % 9 in (2, 8):
                    tareas.append(((2*a-1)//3, i+1))
    return 0, 0, 0, len(visto), nodos


def extremos():
    for w, h, c in [(18039, 23, 444241385), (5849775, 40, 249463951176689)]:
        x = valor(w)
        lista = [b for _, b, _ in cadena(x)]
        print('cadena', w, x, trayectoria(x), len(lista), max(lista), c)
        for g in (h-1, h):
            for H in (6*(h-1)//5, 6*h//5):
                t = buscar(c, g, H)
                print('marca', w, g, H, *t)
                exigir(bool(t[0]) == (g == h), (w, g, H))
        for g in ([21, 22, 23] if w == 18039 else [39, 40]):
            ausentes = [b for b in lista if not buscar(b, g, 6*g//5)[0]]
            print('ausencias', w, g, *ausentes)
            exigir((c in ausentes) == (g < h) and (g < h or not ausentes), (w, g))
        exigir(all(buscar(b, h, 6*(h-1)//5)[0] for b in lista), w)


def primera(x):
    for i in range(1, 41):
        x = paso(x)
        if x % 27 == 20:
            return i, 0, i
        if x % 27 == 26:
            r, _ = factor(x+1, 2)
            for j in range(r+2):
                exigir(x % 27 == (26 if j <= r else 13), x)
                x = paso(x)
            exigir(x % 27 == 20, x)
            return i, r, i+r+2
    return 41, 0, 0


def hojas(a, n):
    pila = [a]
    while pila:
        z = pila.pop()
        if 4*z > n:
            b = z
            while b % 9 != 2:
                b *= 4
            yield b
        else:
            pila.append(4*z)
            if z % 9 == 2:
                pila.append((4*z-2)//3)
            elif z % 9 == 8:
                pila.append((2*z-1)//3)


def censar(d):
    for h in range(13, 22):
        L = 2 << h
        H = 6*h//5
        datos, _ = leer(d, h, H)
        marcas = Counter()
        for v in datos:
            if v < L or v != datos[v]:
                continue
            exigir(elegido(v), v)
            i, r, t = primera(valor(v))
            marcas[i, r, t] += 1
        print('positiva', h, sum(marcas.values()), sum(m for (i, r, t), m in marcas.items() if i > H),
              sum(m for (i, r, t), m in marcas.items() if t > i), max(i for i, _, _ in marcas),
              max(r for _, r, _ in marcas), max(t for _, _, t in marcas))
        # Contrastar la inyección en casos no triviales y en la componente de uno.
        n = 9*L//16
        ejemplos = [2, 11, 20] + [valor(v) for v in datos if datos[v] == v and 4*valor(v) <= n]
        total = 0
        for y in ejemplos:
            a = (8*y-1)//3 if y == 2 else (4*y-2)//3
            # Si y>2 llega a uno, no puede ser periódico, tampoco a.
            exigir(trayectoria(y) >= 1 and (y != 2 or a == 5), y)
            conjunto = list(hojas(a, n))
            exigir(len(set(conjunto)) == len(conjunto), y)
            exigir((3*n)**3 < (9335*len(conjunto))**5*(8*y)**3, y)
            for b in conjunto:
                exigir(b % 9 == 2 and n < 4*b and b//9 < L, b)
                exigir(datos.get(2*(b//9), 0) == datos.get(2*(y//9), 0), (y, b))
            total += len(conjunto)
        print('inyeccion', h, len(ejemplos), total)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('datos', type=Path)
    args = parser.parse_args()
    censar(args.datos)
    extremos()
