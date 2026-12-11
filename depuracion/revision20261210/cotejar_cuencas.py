"""Coteja los ciclos de 3n−1 y las leyes binarias desde parejas con la misma frecuencia."""
import argparse
from collections import Counter

from construir_visita_cuarto import etiqueta, paso


CICLOS = {1: (1,1), 5: (3,2), 17: (11,7)}


def clasificar(z, plazo):
    x = -z
    for _ in range(plazo):
        if -x in CICLOS:
            break
        x = paso(x)
    else:
        raise ValueError(f"Magnitud {z} sin clasificar hasta el reloj {plazo}.")
    destino = -x
    y = z
    while y%2 == 0:
        y //= 2
    for _ in range(plazo):
        if y in CICLOS:
            assert y == destino
            return y
        v = 3*y-1
        y = v >> ((v & -v).bit_length()-1)
    raise ValueError(f"Falta el cotejo por impares de {z}.")


def tabla(c, radio, plazo):
    l, r = CICLOS[c]
    assert etiqueta(-c,l) == (-c,r)
    assert all(3**etiqueta(-c,j)[1] >= 2**j for j in range(l+1))
    destinos = {d:clasificar(c+d,plazo) for d in range(1,radio+1)}
    visitan = [d for d in destinos if destinos[d] == c]
    print(f"c={c} primeros doce={[d for d in visitan if d<=12]} "
          f"hasta {radio}: {len(visitan)} predichos; cuencas {dict(sorted(Counter(destinos.values()).items()))}")
    return visitan


def ley(c, d, b, h):
    l,r = CICLOS[c]
    t = b*l
    v, s = etiqueta(-c-d,t)
    g = s-b*r
    patron = {}
    for u in range(1,2**h+1):
        m = (u << t)-c
        x,peso_c = etiqueta(m,t)
        y,peso_d = etiqueta(m-d,t)
        assert x == 3**(b*r)*u-c and y == 3**s*u+v
        xx, sc = etiqueta(x,h)
        yy, sd = etiqueta(y,h)
        patron[x%2**h] = (xx == yy and peso_c+sc == peso_d+sd)
    return (-v,g),patron


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    for nombre in ("radio","plazo","horizonte","bloques"):
        p.add_argument("--"+nombre, type=int, required=True)
    args = p.parse_args()
    if min(args.radio,args.plazo,args.horizonte,args.bloques) < 1:
        p.error("Se requieren parámetros positivos.")
    for c in CICLOS:
        visitan = tabla(c,args.radio,args.plazo)
        muestra = [d for d in visitan if d<=12]
        for d in muestra:
            a, p1 = ley(c,d,args.bloques,args.horizonte)
            b, p2 = ley(c,d,args.bloques+1,args.horizonte)
            assert a == b and p1 == p2
        print(f"c={c}: igualdad por cada resto de X a {args.horizonte} bits en {len(muestra)} parejas.")
