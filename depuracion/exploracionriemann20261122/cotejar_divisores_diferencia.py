"""Cotejo entero de los tres divisores en parejas de fechas de una órbita."""
import argparse
from math import gcd

from cotejar_ventanas_una_orbita import paso, ventana


def factores(valores, i, j):
    diferencia = abs(valores[j] - valores[i])
    potencia_de_dos = diferencia & -diferencia
    peso, factor, delta = ventana(valores[i:j])
    assert factor == gcd(delta, diferencia)
    if peso == 0:
        factor = 1
    a = s = 0
    while a < i:
        bit = valores[i - a - 1] % 2
        if bit != valores[j - a - 1] % 2:
            break
        a += 1
        s += bit
    assert (2 ** a) * diferencia == (3 ** s) * abs(valores[j - a] - valores[i - a])
    assert gcd(factor, 6) == 1
    assert diferencia % (potencia_de_dos * 3 ** s * factor) == 0
    return potencia_de_dos, 3 ** s, factor


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--semillas", type=int, default=256)
    parser.add_argument("--pasos", type=int, default=24)
    args = parser.parse_args()
    assert args.semillas > 0 and args.pasos > 0
    assert factores([15, 23, 35, 53], 1, 3) == (2, 3, 5)
    print("Trayectoria de 15, fechas 1 y 3. D=30; factores 2, 3 y 5.")
    total = 0
    for semilla in range(1, args.semillas + 1):
        valores = [semilla]
        for _ in range(args.pasos):
            y = paso(valores[-1])
            if y in valores:
                break
            valores.append(y)
        for j in range(1, len(valores)):
            for i in range(j):
                factores(valores, i, j)
                total += 1
    print(f"{total} parejas, semillas 1..{args.semillas}, hasta {args.pasos} pasos inyectivos.")


if __name__ == "__main__":
    main()
