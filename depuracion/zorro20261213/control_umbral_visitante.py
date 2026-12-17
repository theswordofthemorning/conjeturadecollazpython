"""Cotejo por trayectorias y comparaciones enteras. Decimales sólo para lectura."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction


def comprobar_orbitas(tope):
    total = 0
    for n in range(tope + 1):
        for x in range(1, 2 ** n + 1):
            y = x
            peso = 0
            for _ in range(n):
                if y % 2:
                    y = (3 * y + 1) // 2
                    peso += 1
                else:
                    y //= 2
            assert 2 ** n * (y + 1) <= 3 ** peso * x + 3 ** n
            if x % 3:
                assert y % 3
                e = next(j for j in range(1, 7) if (y << j) % 9 == 7)
                i = ((y << e) - 7) // 9
                assert i % 2 and 9 * i + 7 == y << e
                k = (64 * y - 7) // 9 + 1
                assert i < k
            total += 1
    print(f"Palabras de 0 a {tope} bits, {total} representantes.")


def comprobar_antepasadas(radio, coste):
    # Para x≤radio basta a≤x al buscar la menor antepasada o la mayor
    # pendiente. La palabra vacía ya da a=x y ganancia uno.
    casos = 0
    multiplos = 0
    for tope in range(coste + 1):
        minimo = {}
        maximo = {}
        for a in range(1, radio + 1):
            y = a
            peso = 0
            for j in range(a.bit_length() + 2 * tope):
                if y <= radio and y % 3:
                    minimo.setdefault(y, (a, j, peso))
                    maximo[y] = max(maximo.get(y, 0), Fraction(3 ** peso, 2 ** j))
                if y % 2:
                    if peso == tope:
                        break
                    y = (3 * y + 1) // 2
                    peso += 1
                else:
                    y //= 2
        for x in range(1, radio + 1):
            if x % 3 == 0:
                continue
            a, j, peso = minimo[x]
            centro = x / maximo[x]
            assert centro - Fraction(tope, 3) <= a <= centro
            u = a
            usados = 0
            while u % 3 == 0:
                u = (3 * u + 1) // 2 if u % 2 else u // 2
                usados += 1
            assert usados <= j and 2 * u <= 3 * a + 1
            e = next(t for t in range(1, 7) if (u << t) % 9 == 7)
            i = ((u << e) - 7) // 9
            assert i % 2 and 9 * i + 7 <= 96 * a + 32
            w = 9 * i + 7
            impares = 0
            for _ in range(e + j - usados):
                impares += w % 2
                w = (3 * w + 1) // 2 if w % 2 else w // 2
            assert w == x and impares <= peso
            casos += 1
            multiplos += a % 3 == 0
    print(f"Blancos coprimos hasta {radio}, costes de 0 a {coste}, "
          f"{casos} casos, {multiplos} mínimos múltiplos de tres.")


def comprobar_margen():
    # Centros con signo negativo. Se reconstruye la lista sin leer la de Lean.
    rho = Fraction(47, 78)
    g, e = 17, 0
    niveles = [29]
    for a in range(33):
        if a >= 6:
            j = e - 3
            centro = g + Fraction(3) ** (-j)
            for _ in range(30):
                if centro.numerator % 2:
                    centro = (3 * centro - 1) / 2
                    j -= 1
                else:
                    centro /= 2
            niveles.append(j + 29)
        if g % 2:
            g = (3 * g - 1) // 2
        else:
            g //= 2
            e += 1
    riesgo = sum(rho ** j for j in niveles) + 11 * rho ** 8 / (1 - rho ** 4)
    assert 0 < riesgo < Fraction(1, 2)
    print("Niveles", niveles)
    print("Riesgo acotado por", riesgo)


def comprobar_extremos():
    assert 3 ** 10000 > 2 ** 15849 and 3 ** 200 < 2 ** 317
    assert 61576 * 1585 < 976 * 100000
    assert (621376 - 15000) * 15849 > (976000 - 15000) * 10000
    assert 5000 ** 5000 > 2 ** 4751 * 3153 ** 3153 * 1847 ** 1847
    assert 4000 ** 8000 < 2 ** 7637 * 2499 ** 4998 * 1501 ** 3002
    inferior = Fraction(24, 1000) - Fraction(15 * 1585, 10 ** 6)
    inferior += Fraction(96 * 4751, 100 * 5000)
    superior = Fraction(24, 1000) - Fraction(15 * 15849, 10 ** 7)
    superior += Fraction(96 * 7637, 100 * 8000)
    assert Fraction(9124, 10000) < inferior < superior < Fraction(9167, 10000)
    print("Márgenes exteriores racionales", inferior, superior)


def lectura(cifras):
    with localcontext() as contexto:
        contexto.prec = cifras + 12
        dos = Decimal(2).ln()
        l = Decimal(3).ln() / dos
        for mil in (0, 15):
            p = ((976 - mil) / l + mil - 16) / 960
            entropia = -(p * p.ln() + (1 - p) * (1 - p).ln()) / dos
            valor = (24 - 15 * l + 960 * entropia) / 1000
            print(f"β={mil}/1000, p≈{p:.{cifras}f}, E≈{valor:.{cifras}f}")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--tope", type=int, required=True)
    opciones.add_argument("--cifras", type=int, required=True)
    opciones.add_argument("--radio", type=int, required=True)
    opciones.add_argument("--coste", type=int, required=True)
    argumentos = opciones.parse_args()
    assert argumentos.radio > 0 and argumentos.coste >= 0
    assert argumentos.tope >= 0 and argumentos.cifras > 0
    comprobar_orbitas(argumentos.tope)
    comprobar_antepasadas(argumentos.radio, argumentos.coste)
    comprobar_margen()
    comprobar_extremos()
    lectura(argumentos.cifras)
