"""Contrasta el censo inverso con palabras físicas y la unión en cada resto de m/3."""
import argparse
from fractions import Fraction

from cotejar_fases import paso
from limite_quinta_division import calcular


def raices(tope, potencia, plazo):
    for z in range(7, tope+1, 2):
        x = z
        largo = q = 0
        vistos = set()
        while x not in vistos and x not in (1, 5, 17):
            vistos.add(x)
            n = 3*x-1
            e = (n & -n).bit_length()-1
            q += 1
            largo += e
            if largo > plazo:
                raise ValueError(f"Clasificación incompleta de {z}.")
            x = n >> e
        if x == 5 and q%2 == 0:
            d = largo-3*(q//2)
            if 1 <= d <= potencia:
                yield z, d


def cotejar(tope, impares, potencia, plazo, resto):
    modulo = 3**impares
    metas = [set() for _ in range(potencia+1)]
    for j in range(1, modulo.bit_length()):
        for a in range(2**j):
            y, s = a, 0
            for _ in range(j):
                s += y%2
                y = paso(y)
            if s > impares:
                continue
            for d in range(potencia+1):
                if 3**s > (1 << (j+d)):
                    metas[d].add((s, y%3**s))
    expandidas = []
    for grupo in metas:
        residuos = set()
        for s, y in grupo:
            residuos.update(range(y, modulo, 3**s))
        expandidas.append(residuos)
    indices = list(raices(tope, potencia, plazo))
    indices.append((5, 0))
    visitados = sum(any((2**d*(3*w+resto+5)-z)%modulo in expandidas[d] for z,d in indices)
                    for w in range(modulo//3))
    _, superior = calcular(tope, plazo, impares, potencia, 80, resto)
    assert 1-Fraction(visitados, modulo//3) == superior
    assert Fraction(3*13,3001)*Fraction(45,14)**2*Fraction(49,50)**600 < Fraction(1,10**6)
    assert Fraction(60,3001)*Fraction(49,50)**600 < Fraction(1,10**6)
    print(f"Palabras físicas y métodos inversos: {visitados}/{modulo//3} en la unión.")
    print("Ambos errores de aproximación por el límite son <1 por millón desde b=300.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for nombre in ("tope", "impares", "potencia", "plazo"):
        p.add_argument("--"+nombre, required=True, type=int)
    p.add_argument("--resto-candidato", choices=(0, 1, 2), type=int, default=0)
    a = p.parse_args()
    if min(a.tope,a.impares,a.potencia,a.plazo) < 1:
        p.error("Se requieren parámetros positivos.")
    cotejar(a.tope, a.impares, a.potencia, a.plazo, a.resto_candidato)
