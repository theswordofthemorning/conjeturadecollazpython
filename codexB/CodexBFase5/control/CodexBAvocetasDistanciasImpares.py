"""Distancias impares a la primera discrepancia en el mapa abreviado.

Se leen las fases de [2,3) para todos los D pedidos, D=3 o 5 módulo 6.
Se exige orden de los pesos hasta la primera reunión y se controlan los
dos ejemplos positivos, sin redondeos ni muestreo de fases.
"""

import argparse
import csv
from fractions import Fraction
from pathlib import Path


class Fases:
    """Cada nodo representa [izquierda, derecha) después de i pasos."""

    def __init__(self):
        self.hijos = [None]
        self.nodos = [(0, 1, Fraction(2), Fraction(3))]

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


def buscar(fases, j, tope, citas):
    # q = 3^(peso del rival - peso de la guía), d = visita rival - q por visita guía.
    pendientes = [(0, 1, j)]
    pasos = peso = altura = 0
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
            if z <= 0:
                if z != 0 or r != 1:
                    raise ArithmeticError(("distancia no válida", j, i, r, z))
                citas.append((j, i, *fases.nodos[hijo][2:]))
            else:
                pendientes.append((hijo, r, z))
    return pasos, peso, altura


def barrer(limites, tope):
    fases = Fases()
    pruebas = pasos = peso = maximo = primera = 0
    proximo = 3
    citas = []
    for fin in limites:
        while proximo <= fin:
            p, a, h = buscar(fases, proximo, tope, citas)
            pruebas += 1
            pasos += p
            peso += a
            if h > maximo:
                maximo, primera = h, proximo
            proximo += 2 if proximo % 6 == 3 else 4
        print(fin, pruebas, pasos, peso, len(citas), maximo, primera, flush=True)
        yield fin, pruebas, pasos, peso, len(citas), maximo, primera
    esperadas = [(9, 32, Fraction(512, 243), Fraction(131072, 59049)),
                 (11, 37, Fraction(16384, 6561), Fraction(4194304, 1594323))]
    if sorted(citas) != [x for x in esperadas if x[0] <= limites[-1]]:
        raise ArithmeticError(("reuniones inesperadas", sorted(citas)[:20]))
    print("Citas", sorted(citas), "nodos", len(fases.nodos))


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--distancias", type=int, nargs="+", required=True)
    p.add_argument("--pasos", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True)
    a = p.parse_args()
    if min(a.distancias) < 3 or a.pasos < 1:
        p.error("Distancias desde tres y máximo de pasos positivo")
    filas = list(barrer(sorted(set(a.distancias)), a.pasos))
    with a.salida.open("w", encoding="utf-8", newline="") as f:
        salida = csv.writer(f, lineterminator="\n")
        salida.writerow(("limite", "pruebas", "transiciones", "descartes", "encuentros",
                         "profundidad", "primera"))
        salida.writerows(filas)


if __name__ == "__main__":
    principal()
