"""Clasificación exacta de las comparaciones afines. T continúa después de 1."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import product


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def lista(m, pasos):
    traza = [m]
    for _ in range(pasos):
        traza.append(paso(traza[-1]))
    return traza


def menor(m, h, j):
    vistos = set(lista(m, h))
    for r in range(1, m):
        if vistos.intersection(lista(r, j)):
            return r
    return 0


def admite(ruta, h, j):
    return set(ruta[:h]).isdisjoint(ruta[h:h+j+1])


def union(clases):
    conservadas = []
    for a, p in sorted(clases, key=lambda par: par[1]):
        if all(a%q != b for b, q in conservadas):
            conservadas.append((a, p))
    return sum((Fraction(1, p) for _, p in conservadas), Fraction(0))


def inversa(m, b, h, j):
    """El nodo lleva la progresión completa, su origen racional y el cambio en t."""
    ruta = lista(m, h+j)
    clases = set()
    peso = 0
    for i, y in enumerate(ruta[:h+1]):
        if admite(ruta, i, j):
            pila = [(0, y, y, 1, 2**(h-i)*3**(peso+b), 0, 1)]
            while pila:
                d, centro, u, v, s, t, q = pila.pop()
                if d and u == y*v:
                    continue
                if u < v*m:
                    if q == 1:
                        return Fraction(1)
                    clases.add((t, q))
                    continue
                if d < j:
                    pila.append((d+1, 2*centro, 2*u, v, 2*s, t, q))
                    if s%3 == 0:
                        if centro%3 == 2:
                            pila.append((d+1, (2*centro-1)//3, 2*u-v, 3*v, 2*s//3, t, q))
                    else:
                        i3 = (2-centro)*pow(s, -1, 3)%3
                        a = (2*(centro+s*i3)-1)//3
                        pila.append((d+1, a, 2*u-v, 3*v, 2*s, t+q*i3, 3*q))
        peso += y%2
    return union(clases)


def palabras(m, b, h, j):
    """F(u)=(g*u+c)/p en cada palabra. La pasada desde la derecha acumula sufijos."""
    ruta = lista(m, h+j)
    intervalos = []
    ancho = 3**j
    for i, y in enumerate(ruta[:h+1]):
        if any(ruta[k] == ruta[i+l] for k in range(i) for l in range(j+1)):
            continue
        k = sum(x%2 for x in ruta[:i])+b
        for d in range(j+1):
            for bits in product((0, 1), repeat=d):
                g, c, p = 1, 0, 1
                for letra in bits:
                    p *= 2
                    c *= 2
                    if letra:
                        c += g
                        g *= 3
                    if g*y+c == p*y:
                        break
                else:
                    if g*m+c <= p*y:
                        continue
                    divisor = min(g, 3**k)
                    if (p*y-c)%divisor:
                        continue
                    q = g//divisor
                    if q == 1:
                        return Fraction(1)
                    a = (c-p*y)//divisor*pow(p*2**(h-i), -1, q)%q
                    x = 0
                    paso3 = ancho
                    while paso3 > ancho//q:
                        paso3 //= 3
                        x += (a%3)*paso3
                        a //= 3
                    intervalos.append((x, x+paso3))
    total = borde = 0
    for izq, der in sorted(intervalos):
        total += max(0, der-max(borde, izq))
        borde = max(borde, der)
    return Fraction(total, ancho)


def literal(m, b, h, j):
    """Se visitan los enteros de la prolongación. Se cotejan todas las desigualdades."""
    ruta = lista(m, h+j)
    n = 3**j
    origenes = 0
    for t in range(n):
        sombra = lista(m+2**h*3**b*t, h)
        vale = False
        for i, destino in enumerate(sombra):
            if not admite(ruta, i, j):
                continue
            pila = [(0, destino)]
            while pila:
                d, x = pila.pop()
                visita = lista(x, d)
                y, ganancia = ruta[i], 1
                for l in range(1, d+1):
                    ganancia *= 3**(visita[-1-l]%2)
                    if (visita[-1-l]-y)*ganancia == 2**l*(destino-y):
                        break
                else:
                    if (x-m)*ganancia < 2**d*(destino-y):
                        vale = True
                        break
                    if d < j:
                        pila.append((d+1, 2*x))
                        if x%3 == 2:
                            pila.append((d+1, (2*x-1)//3))
            if vale:
                break
        origenes += int(vale)
    return Fraction(origenes, n)


def imprimir(m, h, j, procedimiento):
    filas = [procedimiento(m, b, h, j) for b in range(1, m+4)]
    media = sum(filas)/len(filas)
    real = menor(m, h, j)
    assert media <= Fraction(1, 2) or real
    print(m, h, j, real, filas[0], filas[1], filas[2], filas.count(1), media, sep=",")


def ejecutar():
    parser = ArgumentParser()
    parser.add_argument("--metodo", choices=("inversa", "palabras", "literal"), required=True)
    parser.add_argument("--origenes", type=int, nargs="+", required=True)
    parser.add_argument("--fechas", type=int, nargs="+", required=True)
    parser.add_argument("--relojes", type=int, nargs="+", required=True)
    opciones = parser.parse_args()
    assert min(opciones.origenes) >= 3
    assert min(opciones.fechas+opciones.relojes) >= 0
    funcion = {"inversa": inversa, "palabras": palabras, "literal": literal}[opciones.metodo]
    print("m,H,J,menor_acotado,fila_1,fila_2,fila_3,llenas,media")
    for m, h, j in product(opciones.origenes, opciones.fechas, opciones.relojes):
        imprimir(m, h, j, funcion)


if __name__ == "__main__":
    ejecutar()
