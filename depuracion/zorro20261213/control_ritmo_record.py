"""Encerrar la frecuencia de récords y contrastar las ventanas con palabras directas."""
import argparse
from fractions import Fraction
from itertools import product

from control_factor_marcas import estacionaria, serie
from control_regreso_total import exigir


def directa(d, pi, masa):
    numerador = 0
    for z, p in enumerate(pi):
        for bits in product(range(2), repeat=d):
            v = z
            potencia = 1
            visitas = []
            for i, bit in enumerate(bits):
                if v == 20:
                    visitas.append((i, potencia))
                a = 3**bit*v+bit
                v = ((a+27*(a % 2))//2) % 27
                potencia *= 3**bit
            if v == 20 and all(potencia > tres*2**(d-i) for i, tres in visitas):
                numerador += p*potencia
    return Fraction(numerador, masa*4**d)


def logaritmo(a, n):
    z = Fraction(a-1, a+1)
    inferior = 2*sum(z**(2*j+1)/(2*j+1) for j in range(n))
    superior = inferior+2*z**(2*n+1)/((2*n+1)*(1-z*z))
    return inferior, superior


def intervalo(nombre, a, b, escala):
    exigir(0 < a <= b, nombre)
    print(nombre, "por", escala, "entre", int(a*escala),
          "y", -(-b.numerator*escala//b.denominator))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--profundidad", type=int, required=True)
    parser.add_argument("--directo", type=int, required=True)
    parser.add_argument("--terminos", type=int, required=True)
    parser.add_argument("--cifras", type=int, required=True)
    args = parser.parse_args()
    if (not 0 <= args.directo <= args.profundidad or args.terminos < 1
            or args.cifras < 1):
        parser.error("Profundidades ordenadas, términos y cifras positivos")
    pi, masa = estacionaria()
    for d, (A, _) in enumerate(serie(args.profundidad, pi, masa)):
        if d <= args.directo:
            exigir(A == directa(d, pi, masa), (d, A))
    print("Ventanas directas hasta", args.directo, "recurrencia hasta", d)
    rho = Fraction(483, 500)
    exigir(2*rho*rho-1 > 0 and (2*rho*rho-1)**2 > Fraction(3, 4), rho)
    error = rho**(d+1)/(1-rho)
    a, b = logaritmo(2, args.terminos)
    c, e = logaritmo(3, args.terminos)
    mu = Fraction(3, 4)*c-b
    superior = Fraction(3, 4)*e-a
    escala = 10**args.cifras
    intervalo("A", A-error, A, escala)
    intervalo("deriva", mu, superior, escala)
    intervalo("récords por logaritmo natural", (A-error)/superior, A/mu, escala)
    intervalo("cota por dos bits", Fraction(3, 16)/(e-a), Fraction(3, 16)/(c-b), escala)


if __name__ == "__main__":
    main()
