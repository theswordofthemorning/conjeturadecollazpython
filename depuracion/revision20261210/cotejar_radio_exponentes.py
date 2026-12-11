"""Coteja la selección por tramos y la ley condicional de cada representante."""
import argparse
from collections import Counter
from math import comb

from construir_visita_cuarto import etiqueta


def tramos(b, indices, u, s):
    anteriores = None
    representantes = []
    for e in indices:
        y, peso = etiqueta(3**(3*b-e) * u-1, s)
        estado = (y, 3*b-e+peso)
        if estado != anteriores:
            representantes.append(e)
        anteriores = estado
    return tuple(representantes)


def verificar(b, s, indices):
    modulo = 2**s
    aristas_vivas = sum(etiqueta(2*y, s+1) != etiqueta(2*y+1, s+1) for y in range(modulo))
    total_tramos = 0
    for u in range(1, modulo+1):
        representantes = tramos(b, indices, u, s)
        total_tramos += len(representantes)
        cuentas = {e:Counter() for e in representantes}
        for k in range(modulo):
            v = u+modulo*k
            assert tramos(b, indices, v, s) == representantes
            cursor = 0
            cuenta_tramo = None
            for e in indices:
                y, _ = etiqueta(3**(3*b-e)*v-1, s)
                _, peso = etiqueta(y, s)
                if cursor < len(representantes) and e == representantes[cursor]:
                    cuenta_tramo = peso
                    cuentas[e][peso] += 1
                    cursor += 1
                else:
                    assert peso == cuenta_tramo
        for cuenta in cuentas.values():
            assert all(cuenta[i] == comb(s, i) for i in range(s+1))
    assert total_tramos == modulo + (len(indices)-1)*aristas_vivas
    print(f"b={b}, e={indices[0]}…{indices[-1]}, s={s}: {modulo} clases, "
          f"suma de tramos {total_tramos}, aristas vivas por índice {aristas_vivas}/{modulo}.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bloques", type=int, nargs="+", required=True)
    p.add_argument("--plazos", type=int, nargs="+", required=True)
    args = p.parse_args()
    if min(args.bloques) < 3 or min(args.plazos) < 1:
        p.error("Se requieren b≥3 y plazos positivos.")
    for b in args.bloques:
        for s in args.plazos:
            verificar(b, s, range(3, 3*b+1))
