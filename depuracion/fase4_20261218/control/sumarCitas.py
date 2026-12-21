"""Unidades físicas, solapes y denominador común al corte 46."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import csv
import ast


def sumar(fisica, cruce, restantes):
    def leer(fichero):
        with fichero.open() as f:
            yield from csv.reader(f)
    masas = {int(d): int(n) for d,h,n in leer(restantes) if h=="46"}
    referencia = cruce.read_text().splitlines()
    den = 589824*2**31*3**14
    casos = 0
    for i, fila in enumerate(leer(fisica)):
        d, *cant, a, casas, partes = map(int, fila)
        b = Fraction(partes, den*448)
        total = 1-Fraction(masas[d]-a,den)+b
        assert d == (6,22)[i] and casas == 6130
        assert list(enumerate(cant,3)) == ast.literal_eval(referencia[4*i].split("cinco ")[1])
        assert referencia[4*i+2] == f"D {d} cinco en unidades {a} ciudad en fracción {b}"
        assert referencia[4*i+3].split(" porcentaje")[0] == f"D {d} global {total}"
        print("D",d,"unidades de cinco",a,"partes de ciudad",partes,"de",den*448)
        print("D",d,"global",total)
        if i == 0:
            previo, anterior = total, a
        else:
            print("Ganancia sobre F4-31", total-previo)
            print("Solape adicional en las cinco",anterior-a)
        casos += 1
    assert casos == 2


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("fisica","cruce","restantes"):
        p.add_argument("--"+nombre, type=Path, required=True)
    sumar(**vars(p.parse_args()))
