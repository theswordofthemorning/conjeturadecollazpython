"""Control de las discrepancias por visitas enteras en la franja de dos a tres.

Se calculan primero todos los cortes de fase hasta la profundidad
elegida. En cada prefijo se extiende el representante
binario mínimo. La segunda órbita se evalúa sobre enteros positivos.
"""

import argparse
from bisect import bisect_left
import csv
from pathlib import Path
from fractions import Fraction


def cortes(largo):
    """Pares (piso, fase del piso). Se incluyen todos los extremos izquierdos."""
    lista = []
    representantes = {Fraction(2)}
    p, w = 1, 0
    for i in range(1, largo+1):
        if 3*p <= 2**i:
            w += 1
            p *= 3
        t = Fraction(2**i, p)
        lista.append((w, t))
        if 2 <= t < 3:
            representantes.add(t)
    return lista, sorted(representantes)


class Visitas:
    """Perfiles de la guía, por rangos de índices de fase del peso."""

    def __init__(self, largo):
        lista, fases = cortes(largo)
        self.partes = [(a, bisect_left(fases, t)) for a, t in lista]
        self.pasos = [(0, 0, len(fases), 0, 0)]
        self.hijos = [None]
        self.potencias = [3**i for i in range(largo+1)]
        self.cantidad = len(fases)

    def avanzar(self, indice):
        i, izq, der, peso, visita = self.pasos[indice]
        if i >= len(self.partes):
            raise ArithmeticError(("ampliar profundidad", i))
        minimo, corte = self.partes[i]
        fila = []
        for a, b, total in ((izq, min(der, corte), minimo+1),
                            (max(izq, corte), der, minimo)):
            if a >= b:
                continue
            impar = total-peso
            if impar not in (0, 1):
                raise ArithmeticError(("perfil", i, a, b, total))
            bit = (visita % 2) ^ impar
            z = visita+bit*self.potencias[peso]
            imagen = (3*z+1)//2 if impar else z//2
            siguiente = len(self.pasos)
            self.pasos.append((i+1, a, b, total, imagen))
            self.hijos.append(None)
            fila.append((siguiente, bit, total, imagen))
        if not fila:
            raise ArithmeticError(("intervalo vacío", i, izq, der))
        self.hijos[indice] = fila
        return fila


def impares(limite):
    for d in range(3, limite+1, 2):
        if d % 3 != 1:
            yield d


def recorrer(limites, largo):
    arbol = Visitas(largo)
    sucesores, potencias = arbol.hijos, arbol.potencias
    pruebas = vistos = hojas = alto = primero = 0
    citas = []
    corte = 0
    for j in impares(limites[-1]):
        while corte < len(limites) and limites[corte] < j:
            yield limites[corte], pruebas, vistos, hojas, len(citas), alto, primero
            corte += 1
        pruebas += 1
        # La órbita empieza en el representante binario de la guía más j.
        pila = [(0, 1, j, 0)]
        while pila:
            indice, i, x, w = pila.pop()
            if i > alto:
                alto, primero = i, j
            for nuevo, bit, cuenta, visita in sucesores[indice] or arbol.avanzar(indice):
                vistos += 1
                z = x+potencias[w] if bit else x
                b = w+z % 2
                if b < cuenta:
                    hojas += 1
                    continue
                v = (3*z+1)//2 if z % 2 else z//2
                if b == cuenta and v == visita:
                    citas.append((j, i, visita))
                    continue
                pila.append((nuevo, i+1, v, b))
    esperadas = [(9, 32, 3120703355), (11, 37, 55422469370)]
    if citas != [t for t in esperadas if t[0] <= limites[-1]]:
        raise ArithmeticError(("citas", citas[:12]))
    while corte < len(limites):
        yield limites[corte], pruebas, vistos, hojas, len(citas), alto, primero
        corte += 1
    print("Citas", citas, "intervalos", arbol.cantidad, "nodos", len(arbol.hijos))


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--censo", type=Path, required=True)
    p.add_argument("--pasos", type=int, required=True)
    a = p.parse_args()
    with a.censo.open(encoding="utf-8", newline="") as origen:
        lista = csv.reader(origen)
        if next(lista) != ["limite", "pruebas", "transiciones", "descartes",
                            "encuentros", "profundidad", "primera"]:
            raise ValueError("Cabecera desconocida")
        esperado = [tuple(map(int, fila)) for fila in lista]
    limites = [fila[0] for fila in esperado]
    if not limites or limites != sorted(set(limites)) or min(limites) < 3 or a.pasos < 1:
        p.error("Censo creciente desde tres y máximo de pasos positivo")
    for k, fila in enumerate(recorrer(limites, a.pasos)):
        if fila != esperado[k]:
            raise ArithmeticError((fila, esperado[k]))
        print("Conforme", fila, flush=True)
    if k+1 != len(esperado):
        raise ArithmeticError("Censo incompleto")


if __name__ == "__main__":
    principal()
