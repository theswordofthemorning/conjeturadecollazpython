"""Catálogo de últimos cruces para el mapa T.

Al retroceder se exige que el exceso sea entre 0 y E. Se guarda una
ficha cuando por primera vez pasa a E+1. Se comprueba cada sufijo por
iteración directa del representante binario, sin usar el estado inverso.
"""

import argparse
import csv
from collections import defaultdict
from fractions import Fraction
from pathlib import Path


def visita(z):
    return (3*z+1)//2 if z % 2 else z//2


def control(e, r, z, d, l, u, p):
    q = 3**(e+1)
    y = q*z+d
    if not (0 <= z < 2**r and z % 2 and not y % 2 and q <= 2*d+1 and 4*d+1 < (2*r+1)*q):
        raise ArithmeticError(("arco", e, r, z, d))
    inferior, superior = Fraction(1), Fraction(2)
    a = b = 0
    for i in range(r+1):
        t = Fraction(2**i, 3**a)
        inferior, superior = max(inferior, t), min(superior, 3*t)
        if i and not (0 < a-b <= e+1):
            raise ArithmeticError(("cruce", r, i, a, b))
        if i == r:
            break
        if z == y:
            raise ArithmeticError(("reunión anterior", r, i))
        a += z % 2
        b += y % 2
        z, y = visita(z), visita(y)
    if z != y or a-b != e+1 or inferior >= superior:
        raise ArithmeticError(("extremo", r, z, y, a, b))
    if (inferior, superior) != (Fraction(l, p), Fraction(u, p)):
        raise ArithmeticError(("fase", r, inferior, superior, l, u, p))


def fichas(e, f):
    # Después de r pasos, la guía vale (p*z+c)/2**r. La fase
    # normalizada en el comienzo del sufijo está en [l/p,u/p).
    tope = 3**e
    pila = [(0, 1, 0, 1, 3, 1, 0)]
    while pila:
        r, p, c, l, u, q, d = pila.pop()
        for a in (0, 1):
            m = 3**a*p
            izq, der = max(m, 2*l), min(3*m, 2*u)
            if izq >= der:
                continue
            nuevo = 2*c+a*p
            for t in (0, 1):
                s, resto = divmod(q*3**a, 3**t)
                y, resto_y = divmod(2*d+a*q-t, 3**t)
                if resto or resto_y or s < 1 or y < 1:
                    continue
                if r >= f:
                    raise ArithmeticError(("profundidad agotada", e, f))
                if s <= tope:
                    pila.append((r+1, m, nuevo, izq, der, s, y))
                    continue
                if s != 3*tope or (a, t) != (1, 0):
                    raise ArithmeticError(("última bajada", s, a, t))
                modulo = 2**(r+1)
                z = (-nuevo*pow(m, -1, modulo)) % modulo
                control(e, r+1, z, y, izq, der, m)
                yield r+1, z, y, Fraction(izq, m), Fraction(der, m)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--excesos", nargs="+", type=int, required=True)
    parser.add_argument("--pasos", type=int, required=True)
    parser.add_argument("--salida", type=Path, required=True)
    parser.add_argument("--lista", type=Path)
    args = parser.parse_args()
    if min(args.excesos) < 0 or args.pasos < 1:
        parser.error("Se necesita exceso no negativo y plazo positivo")
    grupos = defaultdict(list)
    for e in sorted(set(args.excesos)):
        vistas = set()
        for r, z, d, a, b in fichas(e, args.pasos):
            if (r, z, d) in vistas:
                raise ArithmeticError(("duplicada", e, r, z, d))
            vistas.add((r, z, d))
            grupos[e, r].append((z, d, a, b))
        admitidas = sum(1 for _, _, d in vistas if d % 3)
        print(e, len(vistas), min(i for i, _, _ in vistas), max(i for i, _, _ in vistas),
              min(d for _, _, d in vistas), max(d for _, _, d in vistas), admitidas)
    with args.salida.open("w", encoding="utf-8", newline="") as archivo:
        tabla = csv.writer(archivo, lineterminator="\n")
        tabla.writerow(("exceso", "largo", "fichas", "restos", "desplazamientos", "menor", "mayor"))
        for (e, r), datos in sorted(grupos.items()):
            restos = {z for z, _, _, _ in datos}
            cambios = {d for _, d, _, _ in datos}
            tabla.writerow((e, r, len(datos), len(restos), len(cambios), min(cambios), max(cambios)))
    if args.lista:
        with args.lista.open("w", encoding="utf-8", newline="") as archivo:
            tabla = csv.writer(archivo, lineterminator="\n")
            tabla.writerow(("exceso", "largo", "resto", "desplazamiento", "incluido", "excluido"))
            for (e, r), datos in sorted(grupos.items()):
                for fila in sorted(datos):
                    tabla.writerow((e, r)+fila)


if __name__ == "__main__":
    main()
