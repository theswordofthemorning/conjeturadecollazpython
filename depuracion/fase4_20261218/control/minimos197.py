"""Primeros relojes por trits de t en las casillas elegidas."""
from argparse import ArgumentParser
from collections import Counter
from csv import DictReader
from pathlib import Path


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("--cortes", type=Path, required=True)
    p.add_argument("--detalle", type=Path, required=True)
    op = p.parse_args()
    with op.cortes.open() as f:
        filas = list(DictReader(f))
    tabla = {int(x["r"]): {4: [], 5: []} for x in filas}
    with op.detalle.open() as f:
        for linea in f:
            r, q, z = map(int, linea.split())
            if q in (4, 5):
                tabla[r][q].append(z)
    assert len(tabla) == 6800
    cuenta = Counter()
    print("r,minimo,modulo,uno,dos")
    for fila in filas:
        r = int(fila["r"])
        por_q = tabla[r]
        assert len(por_q[4]) == int(fila["q4"]) <= 1
        assert 1 <= len(por_q[5]) == int(fila["q5"]) <= 2
        q, l = (4, 2) if por_q[4] else (5, 4)
        n = 3**l
        restos = sorted({-(z+1)*pow(2**(q+16), -1, n) % n for z in por_q[q]})
        for z in por_q[q]:
            assert sum((z+2**(q+16)*a+1) % n == 0 for a in restos) == 1
        assert 3**(l-1)*9 < 2**(q+l-1)
        assert 2**(l+q)*101 < 3**(l+2)*100
        minimo = 388+q+l
        cuenta[minimo, len(restos)] += 1
        print(r, minimo, n, restos[0], restos[1] if len(restos) == 2 else "", sep=",")
    assert cuenta == {(394, 1): 2723, (397, 1): 3950, (397, 2): 127}


if __name__ == "__main__":
    main()
