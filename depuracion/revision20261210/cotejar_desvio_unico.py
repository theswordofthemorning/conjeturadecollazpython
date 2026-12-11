"""Cotas racionales para un desvío opcional desde 4n+1, con n = 3 mod 4."""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction


def clases_de_exito(plazo):
    clases = [set() for _ in range(plazo + 1)]

    def extender(d, suma, constante, usado):
        modulo = 3**d
        if 4 * 2**suma < modulo:
            destino = constante * pow(2, -suma, modulo)
            residuo = (destino - 1) * pow(4, -1, modulo) % modulo
            clases[d].add(residuo)
            return
        if d == plazo:
            return
        for a in ((1, 2) if usado else (1, 2, 3, 4)):
            extender(d + 1, suma + a, 2**a * constante + modulo, usado or a > 2)

    extender(0, 0, 0, False)
    densidad = Fraction()
    for d, residuos in enumerate(clases):
        nuevos = sum(all(r % (3**i) not in clases[i] for i in range(1, d))
                     for r in residuos)
        densidad += Fraction(nuevos, 3**d)
    return densidad


def cota_cola(plazo, corte):
    activos = {(0, False): 1}
    cola = Fraction()
    for d in range(1, corte + 1):
        siguientes = defaultdict(int)
        for (suma, usado), cantidad in activos.items():
            for a in ((1, 2) if usado else (1, 2, 3, 4)):
                if 4 * 2**(suma + a) < 3**d:
                    if d > plazo:
                        cola += Fraction(cantidad, 3**d)
                else:
                    siguientes[suma + a, usado or a > 2] += cantidad
        activos = siguientes
    return cola + Fraction(sum(activos.values()), 3**corte)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--plazo", type=int, default=16)
    parser.add_argument("--corte", type=int, default=120)
    args = parser.parse_args()
    if not 0 <= args.plazo <= args.corte:
        parser.error("Se requiere 0 ≤ plazo ≤ corte.")
    inferior = clases_de_exito(args.plazo)
    superior = inferior + cota_cola(args.plazo, args.corte)
    print("Inferior", inferior, float(inferior))
    print("Superior", superior, float(superior))
