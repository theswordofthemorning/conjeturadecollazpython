"""Cotejo racional de las constantes de reflexión y del saldo actualizado."""
from argparse import ArgumentParser
from fractions import Fraction as F
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from capas import agregado, ancho, cotas_independientes, tabla
from conteos import porcentaje


def comprobar():
    # |u/a| <= 0.107 para cada par de costes. Comprobar el extremo.
    q = F("0.107")
    assert (1-q)**-5+(1+q)**-5 < 2*F("1.19")
    assert F("0.0162")*92000+F("1.5") <= q*F(".2075")*(92000-24100)
    assert F(".2075")*24100 >= 5000
    assert 5*24100 == 4*30125
    assert F("11.45")**3 <= 92000*F(".0164")
    assert F("0.129")**2 > F(".0164")
    assert F("1.415")**2 > 2
    assert 2*F("1.415")+F(3,1000) <= F("2.835")
    assert F(1,10**10)*F("2.835")*F("0.129")*F("1.19")*8*(1000/F(".2075"))**5 <= 30100**2
    assert (61875+25000) <= F("1.41")*61875
    assert F("1.41")**2 / 2 <= 1
    assert 30100**2*F(3,16) <= 13034**2
    assert 13034 + 6 + F(128,6) <= 13062
    assert sum(F(6531,61874+5000*i) for i in range(6)) + F(45000,10**10) < F("0.535")
    assert F(238000-234012,60) - F(238000,7200) >= 33
    assert F("2.718")**33 > 2*10**14
    assert F(2600000-238000,10**14) < F("0.000001")
    assert 6*F(3,4)**20 < F(1,2) and 4*117000*F(1,2)**60 < F("0.000001")


def valores(final, umbrales):
    comprobar()
    cotas_independientes()
    filas = tabla(final)
    print("R,final,excepciones_por_mil_millones,cota_visita_pct")
    for r in umbrales:
        assert 20 <= r <= 640 and r-1 <= final <= 1024
        precio = ancho(r)*48200*agregado(r,final,filas)
        perdida = (precio + F("0.546003"))/F("4315.2")
        d = int(perdida * 10**9)+1
        assert F(d-1,10**9) <= perdida < F(d,10**9)
        print(r,final,d,porcentaje(1-perdida),sep=",")


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--final", type=int, required=True)
    p.add_argument("--umbrales", type=int, nargs="+", required=True)
    valores(**vars(p.parse_args()))
