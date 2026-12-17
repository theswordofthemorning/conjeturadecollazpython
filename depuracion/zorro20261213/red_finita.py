"""Decidir la conexión bajo M siguiendo T desde dos orígenes."""
import argparse
from dataclasses import dataclass
from functools import lru_cache
from math import comb


@dataclass(frozen=True)
class Resultado:
    clase: str
    valor: int
    fecha: int

    def componente(self):
        return self.clase, self.valor


def plazos(M):
    """Cota inicial por bloques de ocho, conservada para comparar."""
    if M < 1:
        raise ValueError("Se requiere un techo positivo")
    k = ((9*(M+1)-1).bit_length()+6)//8
    h = 8*k
    limite = 128*8**h//(3**3*5**5)**k + 257*128*h
    return limite, limite+h


def cola_binomial(h, q):
    """Suma de (w+1-q) por C(h,w) para q ≤ w ≤ h."""
    if not 0 <= q <= h:
        raise ValueError("Se requiere 0 ≤ q ≤ h")
    termino = comb(h, q)
    total = termino
    for w in range(q+1, h+1):
        termino = termino*(h-w+1)//w
        total += (w+1-q)*termino
    return total


@lru_cache(maxsize=64)
def plazos_binomiales(M):
    """Fechas máximas de repetición sin evento y de primer evento."""
    if M < 1:
        raise ValueError("Se requiere un techo positivo")
    h = (9*(M+1)-1).bit_length()-1
    izquierda, derecha = 0, h+1
    while derecha-izquierda > 1:
        medio = (izquierda+derecha)//2
        if 3**medio <= 2**h:
            izquierda = medio
        else:
            derecha = medio
    limite = cola_binomial(h, izquierda)+3*h*h
    return limite, limite+h


def indice_exterior(M, a):
    """Evento dos fechas antes de visitar 27n+20, incluida la marca n=0."""
    if a % 36 == 26:
        n = a//36
    elif a % 108 == 80:
        n = a//108
    else:
        return None
    return n if M < 24*n+17 else None


def clasificar(M, x):
    """Identificar por índice de fuente cerrada o mínimo del ciclo alcanzado."""
    if not 1 <= x <= M:
        raise ValueError("Se requiere 1 ≤ origen ≤ techo")
    _, plazo = plazos_binomiales(M)
    vistos = {}
    a = x
    for i in range(plazo+1):
        if a in vistos:
            inicio = vistos[a]
            minimo = min(y for y, fecha in vistos.items() if fecha >= inicio)
            return Resultado("mínimo del ciclo", minimo, i)
        n = indice_exterior(M, a)
        if n is not None:
            return Resultado("índice de fuente cerrada", n, i+2)
        vistos[a] = i
        a = a//2 if a % 2 == 0 else (3*a+1)//2
    raise ArithmeticError("Se superó el plazo demostrado")


def conectados(M, x, y):
    return clasificar(M, x).componente() == clasificar(M, y).componente()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--techo", type=int, required=True)
    parser.add_argument("--origen", type=int, required=True)
    parser.add_argument("--destino", type=int, required=True)
    args = parser.parse_args()
    M, x, y = args.techo, args.origen, args.destino
    if not (1 <= x <= M and 1 <= y <= M):
        parser.error("Los dos enteros deben estar entre 1 y el techo")
    r, s = clasificar(M, x), clasificar(M, y)
    for a, t in ((x, r), (y, s)):
        print("Origen", a, t.clase, t.valor, "fecha de visita o repetición", t.fecha)
    print("Conectados bajo", M, "sí" if r.componente() == s.componente() else "no")


if __name__ == "__main__":
    main()
