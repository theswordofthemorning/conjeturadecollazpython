"""Coteja listas de parejas enteras y sus longitudes estacionarias por fase."""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction

from construir_visita_cuarto import etiqueta, valoracion
from cotejar_cola_cigarras import por_estados
from cotejar_posicion_intervalo import tramo_central


def pares_fisicos(b, a, v):
    u = 2**a*v
    t = 3*b
    m = 2**t*u - 5
    numero = 0
    for e in range(3, t):
        coeficiente = 3**(t-e+a)*v
        candidato, p = etiqueta(m+5-2**e, t+a+2)
        vecino, q = etiqueta(m+5-2**(e+1), t+a+2)
        if coeficiente % 4 == 1:
            assert candidato == vecino == (coeficiente-1)//4 and p == q == t-e+a
            numero += 1
        else:
            assert p-q == 2
    if b >= 24:
        sitio = m
        for _ in range(t+a+2):
            sitio = (3*sitio+1)//2 if sitio%2 else sitio//2
            assert sitio >= m
    return numero


def reciprocos(h):
    datos = defaultdict(Counter)
    unos = 0
    for u in range(1, 2**h+1):
        a = valoracion(u)
        v = u >> a
        largo, _ = tramo_central(h, u)
        if a+2 > h:
            assert largo == 1
            unos += 1
        else:
            assert largo % 2 == 0
        if a+3 <= h:
            e = 0 if 3**(h+a)*v % 4 == 1 else -1
            z = (3**(h-e+a)*v-1)//4
            signo = -1 if z % 2 else 1
            datos[a, e, signo][largo] += 1
    assert unos == 2
    for (a, _, signo), masas in datos.items():
        t = h-a-3
        fusion, _ = por_estados(2, signo, t)
        media = sum(Fraction(cuenta, largo) for largo, cuenta in masas.items()) / sum(masas.values())
        assert media == Fraction(2**t-fusion, 2**(t+1))
    print(f"h={h}, {unos}/{2**h} clases con tramo unitario, "
          f"{len(datos)} leyes de fase contrastadas con los triángulos.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--horizontes", type=int, nargs="+", required=True)
    p.add_argument("--bloques", type=int, nargs="+", required=True)
    p.add_argument("--valuaciones", type=int, nargs="+", required=True)
    args = p.parse_args()
    if min(args.horizontes) < 1 or min(args.bloques) < 3 or min(args.valuaciones) < 0:
        p.error("Se requieren h≥1, b≥3 y valuaciones no negativas.")
    for b in args.bloques:
        n = sum(pares_fisicos(b, a, v) for a in args.valuaciones for v in (1, 3, 5, 7))
        print(f"b={b}: {n} parejas completas comprobadas en los cuatro restos impares.")
    for h in args.horizontes:
        reciprocos(h)
