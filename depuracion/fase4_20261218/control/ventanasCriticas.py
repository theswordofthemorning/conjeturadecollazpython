"""Certifica las desigualdades de las 19 ventanas sin coma flotante."""
import argparse
from fractions import Fraction


FILAS = (
    (26, 1923), (26, 3846), (39, 5128), (78, 5769), (78, 6410),
    (78, 7051), (78, 7692), (71, 8396), (116, 8827), (114, 9144),
    (92, 9431), (73, 9696), (58, 9940), (47, 10161), (39, 10358),
    (31, 10542), (27, 10700), (21, 10852), (18, 10985),
)
D = Fraction(201, 100000)
UNIDAD = 10**15
DOS_INF, DOS_SUP = 1000000693147418, 1000000693147422
TRES_INF = 1000001098612890


def elevar(a, n, redondeo):
    """Encierra UNIDAD * (a / UNIDAD)^n por debajo (0) o por arriba (1)."""
    if n == 0:
        return UNIDAD
    v = elevar(a, n // 2, redondeo)
    v = v * v // UNIDAD + redondeo
    if n % 2:
        v = v * a // UNIDAD + redondeo
    return v


def matriz(t, c, siguiente):
    """Prueba (2*2^t - 2^(t*c')) (2*3^(t*c)-2^(t*c')) > 2^t * 2^(2*t*c').

    Las unidades enteras para t y para c son respectivamente 1/100 y 1/10000.
    """
    a = elevar(DOS_INF, t * 10000, 0)
    b = elevar(DOS_SUP, t * 10000, 1)
    z = elevar(DOS_SUP, t * siguiente, 1)
    h = elevar(TRES_INF, t * c, 0)
    assert z < min(2 * a, 2 * h)
    diferencia = (2 * a - z) * (2 * h - z) * UNIDAD - b * z**2
    assert diferencia > 0
    return diferencia * 10**9 // UNIDAD**3


def comprobar():
    assert elevar(DOS_INF, 10**6, 1) < 2 * UNIDAD
    assert elevar(DOS_SUP, 10**6, 0) > 2 * UNIDAD
    assert elevar(TRES_INF, 10**6, 1) < 3 * UNIDAD
    assert 3**6309 < 2**10000
    assert 17**6309 * 20**10000 > 10**6309 * 27**10000 * 2**500
    assert D > Fraction(1, 500)
    print("i,t100,c10000,siguiente10000,det_inf_1e9,saldo_inf_1e9")
    c = 0
    deuda = Fraction()
    for i, (t, siguiente) in enumerate(FILAS, 1):
        assert 0 < (siguiente - c) * t <= 50000
        determinante = matriz(t, c, siguiente)
        deuda += D * Fraction(100, t)
        saldo = Fraction(siguiente, 10000) - 1 - deuda
        if i <= 16:
            assert deuda >= D and saldo <= -D
        print(i, t, c, siguiente, determinante, saldo * 10**9 // 1, sep=",")
        c = siguiente
    assert saldo > Fraction(87, 10000)
    determinante = matriz(33, 10000, 10260)
    corto = Fraction(26, 2000) - D * Fraction(100, 33)
    dos = Fraction(26, 1000) - D * (Fraction(100, 33) + 2)
    assert corto > Fraction(69, 10000)
    assert dos > Fraction(6, 1000)
    print(0, 33, 10000, 10260, determinante, corto * 10**9 // 1, sep=",")


if __name__ == "__main__":
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--filas", required=True, type=int, choices=(19,))
    opciones = argumentos.parse_args()
    assert opciones.filas == len(FILAS)
    comprobar()
