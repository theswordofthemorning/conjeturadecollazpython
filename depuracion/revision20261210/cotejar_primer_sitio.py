"""Cobertura de los sitios n y T(n) para n = 3 mod 4."""

from fractions import Fraction
from math import comb


def residuos_de_cruce(j, b, limite):
    factor = 4**j
    modulo = 3**b
    residuos = set()

    def extender(i, suma, constante):
        if i == b:
            sitio = constante * pow(2, -suma, modulo)
            n = (sitio - (factor - 1) // 3) * pow(factor, -1, modulo)
            residuos.add(n % modulo)
            return
        maximo = limite - suma - (b - i - 1)
        for a in range(1, maximo + 1):
            siguiente = suma + a
            if i + 1 < b and factor * 2**siguiente < 3**(i + 1):
                continue
            extender(i + 1, siguiente, 2**a * constante + 3**i)

    extender(0, 0, 0)
    return residuos


def cotas(plazo=14, corte=300):
    if not 1 <= plazo <= corte:
        raise ValueError("Se requiere 1 ≤ plazo ≤ corte.")
    clases = [set() for _ in range(plazo + 1)]
    cola = Fraction()
    maximo_j = ((3**corte).bit_length() - 1 - corte) // 2
    for j in range(maximo_j + 1):
        previos = []
        for b in range(1, corte + 1):
            limite = (3**b).bit_length() - 1 - 2 * j
            if limite < b:
                continue
            cantidad = comb(limite, b) - sum(
                c * comb(limite - s, b - i) for i, s, c in previos
            )
            if cantidad:
                previos.append((b, limite, cantidad))
                if b <= plazo:
                    clases[b].update(residuos_de_cruce(j, b, limite))
                else:
                    cola += Fraction(cantidad, 3**b)
    inferior = Fraction()
    for b, residuos in enumerate(clases):
        nuevos = sum(all(r % (3**i) not in clases[i] for i in range(1, b))
                     for r in residuos)
        inferior += Fraction(nuevos, 3**b)
    superior = inferior + cola + Fraction(9, 8) * 25 * Fraction(24, 25)**(corte + 1)
    return inferior, superior


if __name__ == "__main__":
    for cota in cotas():
        print(cota, float(cota))
