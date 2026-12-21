"""Proyección desde la derecha de las parejas de palabras con igual peso."""
import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache


def totales(limite):
    # Queda un cero permitido tras el último impar, o no hubo impar aún.
    tabla = {(-1, 0, True): 1}
    for fecha in range(1, limite + 1):
        nueva = defaultdict(int)
        for (ceros, peso, alta), n in tabla.items():
            for bit in (0, 1):
                if ceros == 1 and bit == 0:
                    continue
                z = 0 if bit else (-1 if ceros < 0 else 1)
                w = peso + bit
                nueva[z, w, alta and 3**w > 2**fecha] += n
        tabla = nueva
        yield sum(tabla.values()), sum(n for (_, _, alta), n in tabla.items() if alta)


def proyectar(limite):
    @lru_cache(None)
    def extender(restan, a, b, g):
        pares = []
        # Quedan 'restan' en el origen y 'restan - a' en el visitante.
        for h in range(1, restan - a + 1):
            j = a + h - g
            salto = h + max(-j, 0) - max(-a, 0)
            numerador = (b << salto) + 2**max(j, 0) - 2**max(-j, 0)
            if numerador % 3:
                continue
            c = numerador // 3
            libres = restan - g - max(j, 0)
            factor = 2**max(-j, 0)
            if (c + factor) * 2**libres < factor * 3**libres:
                pares.append((j, c))
        return pares

    @lru_cache(None)
    def prolongar(restan, estados, g):
        # Cada palabra de partida se cuenta una sola vez aunque haya varios
        # visitantes. Se conserva el conjunto completo de estados viables.
        return tuple(sorted({par for a, b in estados for par in extender(restan, a, b, g)}))

    capas = [defaultdict(int) for _ in range(limite + 1)]
    capas[0][((0, 0),), Fraction(1)] = 1
    con_socio = [0] * (limite + 1)
    altas = [0] * (limite + 1)
    for u, tabla in enumerate(capas):
        for (estados, margen), n in tabla.items():
            primera = min((u + max(0, a) for a, b in estados if b < 0), default=limite + 1)
            if primera == u and margen == 1:
                altas[u] += n
            for d in range(primera, limite + 1):
                con_socio[d] += n
            for g in (1, 2):
                if u + g > limite:
                    continue
                nuevos = prolongar(limite - u, estados, g)
                if nuevos:
                    valor = max(Fraction(1), margen * 2**g / 3)
                    capas[u + g][nuevos, valor] += n
        tabla.clear()
    return con_socio, altas


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limite", type=int, required=True)
    limite = parser.parse_args().limite
    if limite < 1:
        parser.error("El límite debe ser positivo.")
    socios, altos = proyectar(limite)
    print("fecha,sin_100,con_socio,altas,altas_con_socio")
    for d, (total, altas) in enumerate(totales(limite), 1):
        assert 0 <= altos[d] <= min(altas, socios[d]) <= total
        print(d, total, socios[d], altas, altos[d], sep=",")


if __name__ == "__main__":
    main()
