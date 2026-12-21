"""Recuento por peso sobre los enteros X=c+729i, con ambos lados terminales."""
from argparse import ArgumentParser
from fractions import Fraction
from pathlib import Path
import csv


def comprobar(tabla, fisico, codigos, cortes):
    def registros(ruta):
        with ruta.open() as f:
            yield from csv.DictReader(f)
    assert fisico.read_bytes() == codigos.read_bytes()
    celdas = {}
    for a in registros(fisico):
        c, s = int(a["c"]), int(a["s"])
        previo = 0
        for w in range(19, 31):
            v = int(a[f"w{w}"])
            assert previo <= v <= 2**16
            celdas[w, c, s] = v
            previo = v
    masas = {(int(a["w"]), int(a["c"]), int(a["s"])): int(a["masa"])
             for a in registros(tabla)}
    assert len(masas) == 11664 and masas.keys() == celdas.keys()
    total = sum(masas[k]*v for k, v in celdas.items())
    cuentas = {int(a["D"]): int(a["resto"]) for a in registros(cortes) if int(a["j"]) == 46}
    assert total == cuentas[22] and cuentas[6] == 5560654980936565674
    assert all(x >= y for x,y in zip(list(cuentas.values()), list(cuentas.values())[1:]))
    print("Celdas iguales", len(celdas))
    print("Pendiente al paso 46", total)
    print("Ganancia sobre D=6", cuentas[6]-total)
    print("Parte del resto anterior a la que se da un socio", Fraction(cuentas[6]-total, cuentas[6]))
    cubierto = 1-Fraction(total, 589824*2**31*3**14)
    print("Fracción global de reunión con menor", cubierto)
    a, b = divmod(100*cubierto.numerator*10**21//cubierto.denominator, 10**21)
    print("Porcentaje truncado antes de sumar las citas", f"{a},{b:021d}")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("tabla","fisico","codigos","cortes"):
        p.add_argument("--"+nombre, type=Path, required=True)
    comprobar(**vars(p.parse_args()))
