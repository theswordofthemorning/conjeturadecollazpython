"""Cruce con todos los lados previos y clasificación de hojas altas."""
import argparse
from collections import Counter

from control_atajo_derecho import parametros
from control_derechas import elegido
from control_primer_codigo import marca
from control_regreso_total import exigir, hojas, paso


def contacto(p, h):
    if h >= 1 and p % 27 == 12:
        return (16*p-3)//27, 1
    if h >= 2 and p % 81 == 8:
        return (32*p-13)//81, 2
    if h >= 2 and p % 81 == 14:
        return (64*p-5)//81, 2
    return None


def cotejar(p, h, x, vistos, cuenta):
    s = 54*p+13
    presentes = set()
    b = x
    for _ in range(h+1):
        presentes.update(hojas(b))
        b = paso(b)
    if x == 81*p+20 and min(presentes) >= s:
        comunes = vistos & presentes
        certificado = contacto(p, h)
        exigir(bool(comunes) == bool(certificado), (p, h, comunes, certificado))
        if certificado is None:
            cuenta["aislados"] += 1
        else:
            q, j = certificado
            exigir(q < p and elegido(2*q+1), (q, p))
            y = 81*q+20
            for _ in range(j):
                y = paso(y)
            exigir(comunes == {s} and s in hojas(y), (q, p, h))
            cuenta["contacto en "+str(j)] += 1
    vistos.update(presentes)


def simultaneas(D, E):
    p = parametros(D, E-1)
    x = 81*p+20
    for i in range(D):
        exigir(min(hojas(x)) >= 54*p+13, (D, E, i))
        if i < E:
            exigir(contacto(p, i) is None, (D, E, p))
        x = paso(x)
    exigir(min(map(marca, hojas(x))) < 2*p+1, (D, E))
    q = (2**(E+1)*((4*p+1)//3**(E-1))-7)//27
    y = 81*q+20
    for _ in range(E):
        y = paso(y)
    exigir(y == 72*p+17 and q < p and elegido(2*q+1), (D, E, q))
    exigir(54*p+13 in hojas(y), (D, E, p))
    hojas.cache_clear()


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--indices", required=True, type=int)
    p.add_argument("--fecha", required=True, type=int)
    args = p.parse_args()
    if min(args.indices, args.fecha) < 1:
        p.error("cantidades positivas")
    for h in range(3):
        vistos = set()
        cuenta = Counter()
        for k in range(args.indices):
            cotejar(k, h, 9*k+2, vistos, cuenta)
            cotejar(k, h, 81*k+20, vistos, cuenta)
        print("plazo", h, "índices", args.indices, "altos", sum(cuenta.values()), sorted(cuenta.items()))
    total = 0
    for D in range(1, args.fecha+1):
        for E in range(1, min(3, D)+1):
            simultaneas(D, E)
            total += 1
    print("pares de fechas construidos", total)


if __name__ == "__main__":
    main()
