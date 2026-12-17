"""Contraste iterando directamente los visitantes para las dos ramas."""
import argparse
from collections import Counter

from control_derechas import elegido
from control_fibra_total import codigo, indice
from control_fuente_entrante import clases
from control_primer_codigo import marca
from control_regreso_total import exigir, hojas, paso


def comprobar(p):
    a, _, sirve = clases(p)
    if not sirve:
        return None
    if a < 19:
        s, = hojas(48*p+11)
        w = marca(s)
        l = indice(w)
        i = a+1
    else:
        u = (4*p+1)//3**19
        l = 2**28*u-9
        w = codigo(l)
        i = 27
    exigir(w < 2*p+1 and elegido(w) and indice(w) == l, (p, a))
    y = 9*l+2
    x = 81*p+20
    for _ in range(i):
        y = paso(y)
    exigir(i <= 27 and y in (72*p+17, 144*p+35) and hojas(x) & hojas(y), (p, i))
    if a >= 19:
        exigir(y == 72*p+17, p)
    j = i
    while y != x and j < 30:
        y = paso(y)
        j += 1
    exigir(y == x, (p, i, j))
    return i, j


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--indices", required=True, type=int)
    p.add_argument("--exponente", required=True, type=int)
    args = p.parse_args()
    if args.indices < 1 or args.exponente < 19:
        p.error("cantidad positiva y exponente máximo de al menos 19")
    real = Counter()
    for p in range(args.indices):
        par = comprobar(p)
        if par is not None:
            real[par] += 1
    print("certificados", sum(real.values()), "en", args.indices, "índices")
    print("fechas del certificado y de la visita", sorted(real.items()))
    total = 0
    for a in range(6, args.exponente+1):
        for u in range(1, 97):
            if u % 3 == 0 or (3**a*u-1) % 4:
                continue
            p = (3**a*u-1)//4
            i, j = comprobar(p)
            if a >= 19:
                exigir((i, j) == (27, 30), (p, i, j))
            elif a == 18:
                exigir(i == 19, (p, i))
            total += 1
    print("pruebas adicionales en valoraciones 6 a", args.exponente, total)


if __name__ == "__main__":
    main()
