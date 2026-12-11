"""Cota racional de primera visita entre el reloj corto y la quinta división."""
import argparse
from fractions import Fraction

from cotejar_fases import paso


def clasificar(z, plazo):
    x = z
    i = q = 0
    vistos = set()
    while x not in (1, 5, 17) and x not in vistos:
        vistos.add(x)
        triple = 3*x-1
        e = (triple & -triple).bit_length()-1
        i += e
        if i > plazo:
            raise ValueError(f"Origen {z} sin clasificar.")
        x = triple >> e
        q += 1
    return x, i, q


def comprobar(tope, plazo, bloques):
    colas = {k: [Fraction(0), Fraction(0)] for k in bloques}
    max_i = max_q = 0
    for z in range(1,tope+1,2):
        x, i, q = clasificar(z, plazo)
        # Cotejo por el atajo con signo, sin agrupación de divisiones.
        y, s = -z, 0
        for _ in range(i):
            s += y%2
            y = paso(y)
        assert (y,s) == (-x,q)
        max_i, max_q = max(max_i,i), max(max_q,q)
        if z == 5 or x != 5 or q%2:
            continue
        d = i-3*(q//2)
        assert d >= 1
        for k in bloques:
            if q > 2*k:
                for h in (0, 1):
                    r = ((5+h)*pow(2,d,3)-z)%3
                    colas[k][h] += Fraction((0,3,12)[r], 5*4**d)
    assert max_q < 599
    print(f"Raíces hasta {tope}, mayor reloj={max_i}, mayor cuenta impar={max_q}.")
    ratio = Fraction(49,50)
    ultimo = tope if tope%2 else tope-1
    extras = Fraction(3*13*45**2,2*ultimo*14**2)*ratio**600
    for k, masas in colas.items():
        cola = Fraction(30,ultimo)*ratio**(2*k)+extras
        cotas = [v+cola for v in masas]
        cotas.append(sum(cotas)/3)
        ppm = [-(int(-v*10**6//1)) for v in cotas]
        print(f"Tras {3*k} pasos y antes de 3b+5: ≤{ppm[0]}, {ppm[1]}, {ppm[2]} "
              "por millón en los restos 0, 1 y la progresión completa.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--tope", type=int, required=True)
    p.add_argument("--plazo", type=int, required=True)
    p.add_argument("--bloques", nargs="+", type=int, required=True)
    a = p.parse_args()
    if min(a.tope,a.plazo) < 1 or min(a.bloques) < 1 or max(a.bloques) > 300:
        p.error("Se requieren topes positivos y cortes entre 1 y 300 bloques.")
    comprobar(a.tope, a.plazo, a.bloques)
