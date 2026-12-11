"""Compara la terna triangular por iteración entera y por clases afines de prefijos."""

import argparse
from collections import Counter

from cotejar_brecha import paso


def particion(etiquetas):
    centro, menos, mas = etiquetas
    if centro == menos == mas:
        return "todas"
    if centro == mas:
        return "solo_mas"
    if centro == menos:
        return "solo_menos"
    if menos == mas:
        return "solo_extremos"
    return "distintas"


def paso_etiqueta(etiqueta):
    valor, impares = etiqueta
    return paso(valor), impares + valor % 2


def directa(x, plazo):
    etiquetas = [(x, 0), (9*x-1, 2), (9*x+1, 2)]
    for _ in range(plazo):
        etiquetas = [paso_etiqueta(e) for e in etiquetas]
    return particion(etiquetas)


def particiones_por_prefijos(plazo):
    # En la clase X = a + 2^t U cada etiqueta es (v + 3^s U, s).
    # El hijo de bit b toma U = b + 2V, dejando V como nuevo parámetro.
    estados = Counter({((0, 0), (-1, 2), (1, 2)): 1})
    for tiempo in range(plazo + 1):
        totales = Counter()
        for etiquetas, peso in estados.items():
            totales[particion(etiquetas)] += peso
        assert sum(totales.values()) == 2**tiempo
        yield totales
        if tiempo == plazo:
            break
        siguientes = Counter()
        for etiquetas, peso in estados.items():
            for bit in (0, 1):
                hijo = []
                for valor, impares in etiquetas:
                    entrada = valor + bit * 3**impares
                    paridad = entrada % 2
                    hijo.append(((3**paridad * entrada + paridad)//2, impares + paridad))
                siguientes[tuple(hijo)] += peso
        estados = siguientes


def verificar(plazo):
    for x in range(1, 258):
        etiquetas = [(16*x, 0), (16*x-4, 0), (16*x+1, 0)]
        for _ in range(4):
            etiquetas = [paso_etiqueta(e) for e in etiquetas]
        assert etiquetas == [(x, 0), (9*x-1, 2), (9*x+1, 2)]
    for t, tabla in enumerate(particiones_por_prefijos(plazo)):
        conteo = Counter(directa(x, t) for x in range(1, 2**t + 1))
        assert tabla == conteo
        todas, mas, menos, extremos, distintas = (tabla[k] for k in
            ("todas", "solo_mas", "solo_menos", "solo_extremos", "distintas"))
        n = 2**t
        p_mas = n - todas - mas
        p_menos = n - todas - menos
        p_dos = n - todas - extremos
        assert 2 * mas == p_dos - distintas + p_menos - p_mas
        assert 2 * menos == p_dos - distintas - p_menos + p_mas
        assert 2 * (extremos + distintas) == p_mas + p_menos - p_dos + distintas
        assert 2 * (n-todas) == p_mas + p_menos + p_dos - distintas
        print(t, todas, mas, menos, extremos, distintas)
    for t in (5, 6):
        if t <= plazo:
            for grupo in ("solo_mas", "solo_menos"):
                clases = [x for x in range(2**t) if directa(x, t) == grupo]
                print("t", t, grupo, "residuos", clases)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--plazo", type=int, required=True)
    args = p.parse_args()
    if args.plazo < 0:
        p.error("El plazo debe ser no negativo.")
    verificar(args.plazo)
