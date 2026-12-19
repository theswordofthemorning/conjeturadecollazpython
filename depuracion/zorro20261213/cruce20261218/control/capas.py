"""Cotas exactas de las franjas, con la recurrencia no empaquetada de conteos."""
import argparse
from fractions import Fraction
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from conteos import escalones, porcentaje, recuento_padres


MARGENES = (0, 16, 25, 52, 59, 79, 102)


def cotas_independientes():
    razon = Fraction(3**27, 2**43)
    assert 3**17 * 1000**17 < 2**27 * 999**17
    assert razon < 1
    suma = sum(Fraction(3**(27*i//43), 2**i) for i in range(43)) / (1-razon)
    assert suma < Fraction(185683, 1000)
    assert Fraction(2, 27) * (suma-1) < Fraction(13681, 1000)
    precio = Fraction(2**16 - 47, 2**16)
    assert 8 * precio * Fraction(1251, 10000) >= 1
    assert 8 * precio * Fraction(1462, 1000) >= Fraction(13681, 1000) - 2 + Fraction(1, 1000)
    # La desigualdad de ganancia se comprueba en los extremos de cada franja.
    for d in range(145):
        techo = Fraction(3)**((d-102)//43)
        extra = sum(Fraction(2, 3**(i+1)) for i in range(3) if d < 102 - 43*i)
        assert techo + extra >= 1


def tabla(final):
    return {b: list(escalones(b, final)) for b in MARGENES}


def ancho(R):
    return 33590 + max(622 - R, 0) + (38965186 - 17600*R)//328


def agregado(R, final, filas):
    n = R - 4
    cola = Fraction(2 * filas[0][final][1], 11 * 2**final)

    def suma(b):
        total = 0
        for j in range(n, final):
            umbral = min(b, 27*(j-n+1)-2)
            total += filas[umbral][j][0] << (final-j)
        return Fraction(total, 2**final) + (78 if b else 1) * cola

    centros = Fraction(1462, 1000) * suma(0)
    recargo = sum(Fraction(2, 3**(i+1)) * suma(102-43*i) for i in range(3))
    return Fraction(494, 1000) * (centros + Fraction(1251, 10000)*recargo)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--padres", required=True, type=Path)
    p.add_argument("--final", required=True, type=int)
    p.add_argument("--umbrales", required=True, type=int, nargs="+")
    args = p.parse_args()
    assert all(20 <= R <= 640 and R-1 <= args.final <= 1024 for R in args.umbrales)
    cotas_independientes()
    padres = dict(recuento_padres(args.padres, max(args.umbrales)))
    filas = tabla(args.final)
    print("R,final,excepciones_por_mil_millones,cota_visita_pct,bits_lista,cota_lista")
    for R in args.umbrales:
        precio = ancho(R) * 48200 * agregado(R, args.final, filas)
        perdida = (precio + Fraction(1208, 1000)) / Fraction(43152, 10)
        d = int(perdida * 10**9) + 1
        assert Fraction(d-1, 10**9) <= perdida < Fraction(d, 10**9)
        print(R, args.final, d, porcentaje(1-perdida), padres[R].bit_length(), padres[R], sep=",")


if __name__ == "__main__":
    principal()
