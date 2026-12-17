"""Comprobar la igualdad en ejemplos pequeños y en una familia sin límite."""
import argparse

from control_regreso_total import exigir, paso
from control_detector_techo import trayectoria


def verificar(v, plazo):
    x = 16*v-1
    M = 18*v-1
    z = (81*v-1)//4
    marcas, pico = trayectoria(x, plazo)
    exigir(M == max([x]+[c for c, _ in marcas]), (x, M, marcas))
    exigir(2*(pico+1) == 9*(M+1), (x, M, pico))
    actual = x
    for _ in range(4):
        actual = paso(actual)
    exigir(actual == pico and paso(paso(actual)) == z, (x, actual, pico, z))
    exigir((M, 6) in marcas, (x, M, marcas))
    return x, M, pico


def controlar(hasta, indices):
    cantidad = 0
    for x in range(1, hasta+1):
        marcas, pico = trayectoria(x, 10000)
        M = max([x]+[c for c, _ in marcas])
        exigir(2*(pico+1) <= 9*(M+1), (x, M, pico))
        cantidad += 2*(pico+1) == 9*(M+1)
    print("Hasta", hasta, "igualdades", cantidad)
    print("v=1, origen, techo, pico", verificar(1, 128))
    for j in indices:
        b = 54*j+25
        v, resto = divmod(2**(b+2)+1, 81)
        exigir(resto == 0, (j, v))
        x, M, pico = verificar(v, b+6)
        exigir(pico == 2**(b+2), (j, pico))
        print("j", j, "bits del origen", x.bit_length(), "pico 2^", b+2,
              "fecha de llegada a 1", b+6)
        if j == 0:
            print("origen, techo, pico", x, M, pico)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--hasta", type=int, required=True)
    parser.add_argument("--indices", type=int, nargs="+", required=True)
    args = parser.parse_args()
    if args.hasta < 1 or min(args.indices) < 0:
        parser.error("Se requieren límite positivo e índices no negativos")
    controlar(args.hasta, args.indices)


if __name__ == "__main__":
    main()
