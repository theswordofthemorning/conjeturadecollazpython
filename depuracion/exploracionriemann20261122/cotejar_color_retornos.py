"""Verifica los relojes y sus tres divisores en tramos enteros."""
import argparse
from collections import defaultdict
from math import gcd

from cotejar_ventanas_una_orbita import paso


def cotejar(semilla, largo, pasado, futuro, modulo):
    valores = [semilla]
    impares = [0]
    relojes = [1 % modulo]
    inverso = pow(3, -1, modulo)
    for _ in range(largo):
        x = valores[-1]
        y = paso(x)
        if y in valores:
            break
        b = x % 2
        valores.append(y)
        impares.append(impares[-1] + b)
        relojes.append(relojes[-1] * 2 * (inverso if b else 1) % modulo)
    grupos = defaultdict(list)
    pares = 0
    for j in range(pasado, len(valores)):
        x = valores[j]
        s = impares[j] - impares[j - pasado]
        palabra = tuple(v % 2 for v in valores[j-pasado:j])
        clave = palabra, x % 2**futuro, x % modulo, relojes[j]
        for i in grupos[clave]:
            q = impares[j] - impares[i]
            h = j - i
            D = abs(x - valores[i])
            assert D and (2**pasado)*D == 3**s * abs(valores[j-pasado] - valores[i-pasado])
            assert pow(2, h, modulo) == pow(3, q, modulo)
            assert D % (2**futuro * 3**s * modulo) == 0
            if q:
                assert gcd(D, abs(2**h - 3**q)) % modulo == 0
            pares += 1
        grupos[clave].append(j)
    return pares, valores


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--semillas", type=int, default=512)
    p.add_argument("--pasos", type=int, default=40)
    args = p.parse_args()
    assert args.semillas > 0 and args.pasos > 0
    total = 0
    for semilla in range(1, args.semillas + 1):
        for d in (5, 7, 25):
            pares, _ = cotejar(semilla, args.pasos, 1, 1, d)
            total += pares
    pares, xs = cotejar(2182171, 86, 2, 3, 11)
    assert pares >= 1 and (xs[2], xs[86]) == (4909886, 4920182)
    assert xs[86]-xs[2] == 8*9*11*13 and 76*(xs[86]-xs[2]) <= xs[2]
    assert sum(x%2 for x in xs[2:86]) == 53
    assert gcd(3**53-2**84, xs[86]-xs[2]) == 11
    print(f"{total} pares del mismo color, {args.semillas} semillas, hasta {args.pasos} pasos, módulos 5, 7, 25.")
    print("Semilla 2182171: fechas 2 y 86, distancia 10296 = 8*9*11*13; factor intermedio 11.")


if __name__ == "__main__":
    main()
