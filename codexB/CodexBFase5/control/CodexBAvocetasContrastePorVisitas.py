"""Contraste entero de la prueba por distancias, sin usar el saldo.

Primero se calculan todos los perfiles posibles hasta la profundidad
elegida por el usuario. En cada prefijo se extiende el representante
binario mínimo. La segunda órbita se evalúa sobre enteros positivos.
"""

import argparse
from fractions import Fraction


def cortes(largo):
    """Pares (piso, fase del piso). Se incluyen todos los extremos izquierdos."""
    lista = []
    representantes = {Fraction(1)}
    p, w = 1, 0
    for i in range(1, largo+1):
        if 3*p <= 2**i:
            w += 1
            p *= 3
        t = Fraction(2**i, p)
        lista.append((w, t))
        if 2*t < 3:
            representantes.add(t)
    return lista, sorted(representantes)


def arbol(largo):
    """El nodo guarda el bit binario añadido, el peso y la nueva visita."""
    lista, representantes = cortes(largo)
    sucesores = [[]]
    for fase in representantes:
        anterior = 0
        n = peso = 0
        for w, t in lista:
            b = w+int(fase < t)
            a = b-peso
            if a not in (0, 1):
                raise ArithmeticError((w, t, fase))
            # El bit nuevo cambia la visita en 3^peso y respeta todo lo anterior.
            bit = (n % 2) ^ a
            n += bit*3**peso
            n = n//2 if a == 0 else (3*n+1)//2
            peso = b
            fila = sucesores[anterior]
            for nuevo, marca, cuenta, visita in fila:
                if marca == bit:
                    if (cuenta, visita) != (peso, n):
                        raise ArithmeticError(("perfil", fase, peso, n))
                    break
            else:
                nuevo = len(sucesores)
                fila.append((nuevo, bit, peso, n))
                sucesores.append([])
            anterior = nuevo
    print("Intervalos y prefijos", len(representantes), len(sucesores))
    return sucesores


def recorrer(limite, largo):
    sucesores = arbol(largo)
    potencias = [3**i for i in range(largo+1)]
    vistos = hojas = alto = primero = 0
    for j in range(4, limite+1, 6):
        # La órbita empieza en el representante binario de la guía más j.
        pila = [(0, 1, j, 0)]
        while pila:
            indice, i, x, w = pila.pop()
            if not sucesores[indice]:
                raise ArithmeticError(("ampliar profundidad", j, i-1))
            if i > alto:
                alto, primero = i, j
            for nuevo, bit, cuenta, visita in sucesores[indice]:
                vistos += 1
                z = x+potencias[w] if bit else x
                b = w+z % 2
                if b < cuenta:
                    hojas += 1
                    continue
                v = (3*z+1)//2 if z % 2 else z//2
                if b == cuenta and v == visita:
                    raise ArithmeticError(("reunión", j, i))
                pila.append((nuevo, i+1, v, b))
    print("Límite, transiciones, descartes, máximo y primera distancia", limite,
          vistos, hojas, alto, primero)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--distancia", type=int, required=True)
    p.add_argument("--pasos", type=int, required=True)
    a = p.parse_args()
    if a.distancia < 4 or a.pasos < 1:
        p.error("Se necesita distancia al menos 4 y pasos positivos")
    recorrer(a.distancia, a.pasos)


if __name__ == "__main__":
    principal()
