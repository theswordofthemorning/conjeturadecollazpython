"""Lectura exacta de todas las fases de la guía para distancias 4 módulo 6.

Se comparte el árbol de prefijos de [1, 3/2). Cada recorrido parte de
una distancia j y termina en una reunión del mismo peso, una violación
del orden de los pesos o un presupuesto imposible. Toda aritmética es
entera o racional. Se corta con error si alguna rama excede la cota.
"""

import argparse
import csv
from fractions import Fraction
from pathlib import Path


class Fases:
    """Cada nodo representa [izquierda, derecha) después de i pasos."""

    def __init__(self):
        self.hijos = [None]
        self.nodos = [(0, 1, Fraction(1), Fraction(3, 2))]

    def agregar(self, i, potencia, a, b):
        self.nodos.append((i, potencia, a, b))
        self.hijos.append(None)
        return len(self.hijos)-1

    def partir(self, indice):
        i, potencia, a, b = self.nodos[indice]
        corte = Fraction(1 << (i+1), potencia)
        ramas = []
        if a < corte:
            ramas.append((1, self.agregar(i+1, 3*potencia, a, min(b, corte))))
        if corte < b:
            ramas.append((0, self.agregar(i+1, potencia, max(a, corte), b)))
        self.hijos[indice] = ramas
        return ramas


def buscar(fases, j):
    # q = 3^(peso del rival - peso de la guía), d = visita rival - q por visita guía.
    pendientes = [(0, 1, j)]
    tope = 18*j*((3*j).bit_length()+1)
    pasos = peso = coste = altura = 0
    while pendientes:
        indice, q, d = pendientes.pop()
        i = fases.nodos[indice][0]+1
        if i > altura:
            altura = i
            if i > tope:
                raise ArithmeticError(("cota", j, i))
        for a, hijo in fases.hijos[indice] or fases.partir(indice):
            pasos += 1
            t = (d+a) & 1
            if t == a:
                r = q
            elif t:
                r = 3*q
            elif q == 1:
                peso += 1
                continue
            else:
                r = q//3
            z = ((3*d+1 if t else d) - (r if a else 0))//2
            if 2*z < r-1:
                coste += 1
            elif z == 0:  # Entonces r=1.
                raise ArithmeticError(("reunión", j, i, *fases.nodos[hijo][2:]))
            else:
                pendientes.append((hijo, r, z))
    return pasos, peso, coste, altura


def barrer(limite, salto):
    fases = Fases()
    pruebas = pasos = peso = coste = maximo = record = 0
    siguiente = 4
    for fin in range(salto, limite+salto, salto):
        fin = min(fin, limite)
        while siguiente <= fin:
            p, a, b, h = buscar(fases, siguiente)
            pruebas += 1
            pasos += p
            peso += a
            coste += b
            if h > maximo:
                maximo = h
                record = siguiente
            siguiente += 6
        yield (fin, pruebas, siguiente-6, (8*siguiente-1)//3+1, pasos,
               peso, coste, len(fases.nodos), maximo, record)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--distancia", type=int, required=True)
    p.add_argument("--salto", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    if min(a.distancia, a.salto) < 4:
        p.error("Distancia y salto deben ser al menos 4")
    with a.salida.open("w", encoding="utf-8", newline="") as f:
        salida = csv.writer(f, lineterminator="\n")
        salida.writerow(("limite", "pruebas", "ultima", "horizonte", "transiciones",
                         "por_peso", "por_coste", "nodos", "maximo", "primera_con_maximo"))
        for fila in barrer(a.distancia, a.salto):
            salida.writerow(fila)
            print(*fila)


if __name__ == "__main__":
    principal()
