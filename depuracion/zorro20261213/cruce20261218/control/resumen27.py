"""Pisos de densidad para la primera cita exacta a partir del paso 29.

El denominador por fila a fecha h es 10**12 * 2**(h-16) dentro del padre.
Al sumar las fechas resulta 10**12 * 4096. Se conserva el descuento de
Victus 3 sólo en las filas donde se calculó y sólo para la unión.
"""
from argparse import ArgumentParser
from csv import DictReader, writer
from fractions import Fraction
from pathlib import Path

DEN = 10**12


def resumen(filas, referencia, salida):
    originales = {}
    with referencia.open() as f:
        for linea in DictReader(f):
            r, b, n, x, m, c, d, q, bruto, union, coste = map(int, linea.values())
            assert r not in originales and n == r+589824*b and x == 3*m+2
            assert 0 <= union <= bruto
            assert coste == c+d-DEN*(bruto-union)//3**q
            originales[r] = (b, x, c, d, coste)
    assert len(originales) == 6800
    cuentas = {r: [0]*4 for r in originales}
    puestos = {r: 1 for r in originales}
    cotejo = set()
    with filas.open() as f:
        for linea in DictReader(f):
            r, b, x, c, d = map(int, linea.values())
            assert puestos[r] < b < 2048
            puestos[r] = b
            assert x%3 == 2 and c+d < 42*DEN//100
            n = r+589824*b
            assert 8*n <= 9*(x//3) < 9*n
            vieja = originales[r]
            coste = c+d
            if b == vieja[0]:
                assert (b,x,c,d) == vieja[:4] and r not in cotejo
                coste = vieja[4]
                cotejo.add(r)
            assert 0 < coste <= c+d
            datos = cuentas[r]
            datos[0] += 1
            datos[1] += DEN-min(c,coste)
            datos[2] += DEN-c-d
            datos[3] += DEN-coste
    assert cotejo == set(originales)
    with salida.open("w") as f:
        w = writer(f, lineterminator="\n")
        w.writerow(["padre","filas","centro","ambos_bruto","ambos_neto"])
        for r, datos in cuentas.items():
            w.writerow([r, *datos])
    print("Padres",len(cuentas))
    for i, campo in enumerate(("Filas", "Centro", "Ambos bruto", "Ambos neto")):
        a = [(v[i],r) for r,v in cuentas.items()]
        total = sum(y for y,_ in a)
        print(campo, "total", total, "mínimo", min(a), "máximo", max(a),
              "piloto", cuentas[212383][i])
        if i > 0:
            print("Piso h>=29 medio",Fraction(total,4096*DEN*len(cuentas)),
                  "uniforme",Fraction(min(a)[0],4096*DEN))


if __name__ == "__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("filas", "referencia", "salida"):
        p.add_argument("--"+nombre, type=Path, required=True)
    resumen(**vars(p.parse_args()))
