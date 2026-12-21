"""Coste de la cola y densidad de primera cita en 389, por casilla."""
from argparse import ArgumentParser
from csv import DictReader
from fractions import Fraction
from math import lcm
from pathlib import Path


def sobrecoste(q, h, plazo):
    # Primera superación en la continuación inversa posterior al corte.
    assert 2**(plazo+q) > 3**(h+2)
    vivos = {0: 1}
    coste = Fraction()
    for i in range(1, plazo+1):
        siguientes = {}
        for n, cantidad in vivos.items():
            siguientes[n] = siguientes.get(n, 0)+cantidad
            if 3**(n+3) > 2**(q+i):
                if n+1 > h:
                    coste += Fraction(cantidad, 3**(n+1))
            else:
                siguientes[n+1] = siguientes.get(n+1, 0)+cantidad
        vivos = siguientes
    return coste+Fraction(sum(c*3**(n+4) for n, c in vivos.items()), 4**(plazo+q))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--cortes", type=Path, required=True)
    p.add_argument("--uniones", type=Path, required=True)
    p.add_argument("--plazo", type=int, required=True)
    op = p.parse_args()
    with op.cortes.open() as f:
        cortes = list(DictReader(f))
    with op.uniones.open() as f:
        tabla = DictReader(f)
        clave = tabla.fieldnames[1]
        h = int(clave.removeprefix("union"))
        mapa = {int(x["r"]): int(x[clave]) for x in tabla}
    assert len(mapa) == len(cortes) == 6800
    assert set(mapa) == {int(f["r"]) for f in cortes}
    Q = 15
    pesos = {f"q{q}": sobrecoste(q, h, op.plazo) for q in range(4, Q)}
    # Agrupar las entradas impares por sus primeros 13 bits.
    G = Fraction(3**246, 2**388)
    ancho = Fraction(8, 3)*Fraction(5, 6)**12+Fraction(1, 6)/G
    resto = Fraction(162, 2**Q)*ancho+Fraction(108*2**12, 4**Q)
    escala = lcm(3**h, resto.denominator, *[s.denominator for s in pesos.values()])
    coef = {k: int(b*escala) for k, b in pesos.items()}
    print("r,primera_minima_ppm,primera_maxima_ppm")
    for fila in cortes:
        r = int(fila["r"])
        assert int(fila["antes"]) == 0 and 0 <= mapa[r] <= 3**h
        libre = escala-mapa[r]*(escala//3**h)
        bajo = libre-int(resto*escala)-sum(int(fila[q])*c for q, c in coef.items())
        print(r, 10**6*bajo//escala, -((-10**6*libre)//escala), sep=",")


if __name__ == "__main__":
    main()
