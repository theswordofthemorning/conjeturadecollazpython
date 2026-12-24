"""Contraste literal de las copias impares de R1174–1181."""

import argparse
from collections import defaultdict


def firma(x, altura):
    peso = 0
    for _ in range(altura):
        if x % 2:
            peso += 1
            x = (3 * x + 1) // 2
        else:
            x //= 2
    return peso, x


def comprueba(altura):
    ancho = 2**altura
    grupos = defaultdict(list)
    for i in range(1, ancho):
        grupos[firma(i, altura)].append(i)
    solos = {f: v for f, v in grupos.items() if all(i % 2 == 0 for i in v)}
    altos = {f: v for f, v in solos.items() if f[0] >= 2}
    esperados = {}
    for b in (0, 1):
        extremo = ancho // 2**b
        for margen, distancias in ((1, (2,)), (3, (8, 6))):
            w = altura - b - margen
            if w >= 2:
                esperados[w, (3**w - 1) // 2**b] = [extremo - e for e in distancias]
    if altos != esperados:
        raise ValueError((altura, altos, esperados))
    bajas = set(solos) - set(altos)
    if bajas != ({(1, 1 if altura % 2 else 2)} if altura >= 2 else set()):
        raise ValueError((altura, bajas))
    elegidos = list(range(1, ancho, 2))
    elegidos.extend(h - e for h in (ancho // 2, ancho) for e in (2, 8) if h > e)
    firmas = {firma(i, altura) for i in set(elegidos)}
    omitidas = {f for f in grupos if f[0] >= 2} - firmas
    if omitidas:
        raise ValueError((altura, omitidas))
    print(altura, ancho - 1, len(grupos), len(solos), sum(map(len, altos.values())),
          len(set(elegidos)), len(omitidas))


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, required=True)
    fin = p.parse_args().hasta
    if fin < 1:
        p.error("se requiere altura positiva")
    print("d columnas firmas sin_impar posiciones_altas elegidos omitidas_altas")
    for altura in range(1, fin + 1):
        comprueba(altura)


if __name__ == "__main__":
    principal()
