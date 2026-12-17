"""Márgenes de las rutas, redondeos de fechas y lectura decimal del exponente."""

import argparse
from decimal import Decimal, localcontext
from fractions import Fraction


def margenes():
    assert 2 ** 79247 < 3 ** 50000 < 2 ** 79249
    eta = Fraction(976, 1000) + Fraction(9, 40000)
    s = Fraction(2, 125)
    minimo = Fraction(79247, 50000)
    maximo = Fraction(79249, 50000)
    assert (eta / minimo - s) / (eta - s) < Fraction(62479, 100000)
    assert (Fraction(976, 1000) / maximo - s) / Fraction(960, 1000) > Fraction(62477, 100000)
    ventaja = (s - Fraction(1, 1250)) * Fraction(4, 11)
    perdida = (eta - s) * Fraction(23, 4000)
    assert ventaja - perdida == Fraction(10523, 1760000000)
    reserva = 1 - eta - Fraction(15, 1000) * maximo
    assert reserva == Fraction(3, 10000000)
    assert 10000 ** 10000 > 2 ** 9545 * 6248 ** 6248 * 3752 ** 3752
    print("Margen de nivel", ventaja - perdida)
    print("Margen de representantes por h mayor que", reserva)


def fechas(h, extra):
    s = (2 * h + 124) // 125
    plazo = 122 * (h + 5) // 125 + 1
    b = plazo + 9 * h // 40000 + extra + 1
    return s, plazo, b, h // 1250


def redondeos(extra):
    # Al sumar 40000 no cambia la parte fraccionaria de ninguno de los pisos.
    for h in range(40000, 80000, 5):
        s, plazo, b, ultimo = fechas(h, extra)
        assert tuple(x - y for x, y in zip(fechas(h + 40000, extra),
                                             (s, plazo, b, ultimo))) == (640, 39040, 39049, 32)
        for d in {0, ultimo, h // 5000}:
            a = s - d - 1
            assert a >= 6
            assert b - d - 1 - a == b - d - (a + 1) == b - s
        assert plazo + h // 40000 + h // 5000 + 1 <= b
        assert plazo + 9 * h // 40000 + extra + 1 == b
    print(f"8000 residuos de h=5n por periodo, extra fijo={extra}")


def lectura(cifras):
    with localcontext() as contexto:
        contexto.prec = cifras + 16
        dos = Decimal(2).ln()
        l = Decimal(3).ln() / dos
        for u in (0, 1, 9):
            eta = Decimal(39040 + u) / 40000
            sigma = Decimal(2) / 125
            p = (eta / l - sigma) / (eta - sigma)
            entropia = -(p * p.ln() + (1 - p) * (1 - p).ln()) / dos
            e = 1 - eta - Decimal(15) / 1000 * l + (eta - sigma) * entropia
            print(f"u={u}/40000, p≈{p:.{cifras}f}, E≈{e:.{cifras}f}")


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--extra", type=int, required=True)
    opciones.add_argument("--cifras", type=int, required=True)
    arg = opciones.parse_args()
    assert arg.extra >= 0 and arg.cifras >= 1
    margenes()
    redondeos(arg.extra)
    lectura(arg.cifras)
