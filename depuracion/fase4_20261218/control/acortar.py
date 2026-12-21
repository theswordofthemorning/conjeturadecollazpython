"""Descuento global en 46 conservando las mismas visitas y dejando libre la altura."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from pathlib import Path
import csv
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from persisten import fisico, admite, Prueba, Precios, viable
from resumen import presentar


def pruebas(r, d, w16, k, c, w, t14, modelo):
    j0 = 16+d+3*k
    assert 30 <= j0 and j0+5>46
    t = list(fisico(r, d, w16, k, 48))
    fallo = -1
    inversa = -1
    # Al abandonar la fase, la primera mitad que lee resto 1 impone 0.
    for j, b, x, peso in t[:17]:
        assert b%16384 == t14 and x%729 == c and w == peso
        y = x
        while y%3 == 2:
            y = (y if y%2 == 0 else 3*y+1)//2
        assert y%3 == 1
        s = y%2
        u = int(j <= j0)
        assert s == u and (s or j>30)
        if not viable(modelo, j, w, 2*c+u) and fallo < 0:
            fallo = j
        if not admite(x, j, peso, s) and inversa < 0:
            inversa = j
        bit = int((j<=j0) and ((j-16-d)%3 != 2))
        assert bit == x%2
        w += bit
        c = ((3*c+1 if bit else c)*365)%729
    assert inversa == fallo
    return fallo


def contar(tabla, previo):
    modelo = Prueba(Precios(7), 6)
    with previo.open() as f:
        a = next(csv.DictReader(f))
        assert int(a["H"]) == 46
        antes = 1-Fraction(6800*int(a["resto_con_nueve"]), 589824*int(a["denominador"]))
    aportes, visitas, controles = Counter(), Counter(), Counter()
    longitud = {}
    with tabla.open() as f:
        for fila in csv.DictReader(f):
            r, w, d, b, peso, c, m0, m1 = [int(v) for v in fila.values()]
            k0 = (46-16-d-5)//3+1
            ki = (46-16-d+2)//3
            assert k0 <= ki
            for k in range(k0):
                assert 16+d+3*k+5<=46 and 3**(w+2*k+1)<2**(16+d+3*k+5)
            if not m1:
                continue
            for k in range(k0, ki+1):
                fallo = pruebas(r, d, w, k, c, peso, b, modelo)
                controles[w, k, fallo] += 1
                if fallo > 0:
                    continue
                if k == ki:
                    assert 16+d+3*k >= 46
                delta = Fraction(m1, 589824*3**14*2**(d+3*k+5))
                if k == ki:
                    delta *= Fraction(8, 7)
                if w not in longitud:
                    longitud[w] = k
                else:
                    longitud[w] = min(k, longitud[w])
                aportes[w] += delta
                visitas[r] += delta
    assert len(visitas) == 6130
    union = sum(aportes.values(),Fraction(0))
    assert union == sum(visitas.values(),Fraction(0))
    for clave, total in sorted(controles.items()):
        print("peso, k, fallo (-1 sobrevive)", *clave, "casas", total)
    print("primer k con ganancia", sorted(longitud.items()))
    print("incremento sobre F4-17", union)
    print("fracción global", antes+union)
    print("porcentaje global", presentar(100*(antes+union)))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tabla", required=True, type=Path)
    p.add_argument("--previo", required=True, type=Path)
    o = p.parse_args()
    contar(o.tabla, o.previo)
