"""Sigue las dos continuaciones desde la quinta división y todos los vecinos hasta trece."""
import argparse

from construir_visita_cuarto import etiqueta, paso


def construir(b, proteger):
    t, j = 3*b, 3*b+5
    m = ((5*pow(9**b, -1, 32)%32) << t)-5
    x, q = etiqueta(m, j)
    z, w = etiqueta(m-12, j)
    assert q == 2*b and (x,q) != (z,w)
    for d in range(1, 12):
        assert etiqueta(m-d, j)[1] >= q+2
    cambios = []
    while 3**q >= 2**j:
        riesgo = proteger and q == w+1 and x == 3*z+1
        if x%2 != int(riesgo):
            m += 1 << j
            x += 3**q
            z += 3**w
        if riesgo:
            cambios.append(j+1)
        q += x%2
        w += z%2
        x, z = paso(x), paso(z)
        j += 1
    assert len(cambios) <= 1
    assert j == (3**(2*b+len(cambios))).bit_length()
    m += (1 << j)*((-m*pow(2**j, -1, 3))%3)
    return m, j, cambios


def comprobar(b, proteger):
    m, D, cambios = construir(b, proteger)
    sitios = [m-d for d in range(14)]
    pesos = [0]*14
    primeras = {}
    for j in range(1,D+1):
        for d, x in enumerate(sitios):
            pesos[d] += x%2
            sitios[d] = paso(x)
        assert (sitios[0] < m) == (j == D)
        if j < D:
            for d in range(1,14):
                if sitios[d] == sitios[0] and pesos[d] == pesos[0]:
                    primeras.setdefault(d, j)
    assert primeras[13] == 3*b+5 and min(primeras) >= 12
    if proteger:
        assert min(primeras) == 13
    print(f"b={b} protección={proteger} D={D} impares añadidos en {cambios} "
          f"citas equilibradas hasta distancia 13={dict(sorted(primeras.items()))}")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bloques", nargs="+", type=int, required=True)
    args = p.parse_args()
    if min(args.bloques) < 30:
        p.error("Se requiere b≥30.")
    for b in args.bloques:
        for proteger in (False, True):
            comprobar(b, proteger)
