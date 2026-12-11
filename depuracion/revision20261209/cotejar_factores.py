"""Compara exactamente las masas binarias de primer cruce y su cobertura ternaria."""

import argparse
from collections import Counter
from fractions import Fraction


def masas(factor, plazo):
    estados = {0: 1}
    probabilidad = masa = Fraction()
    for j in range(1, plazo+1):
        nuevos = Counter()
        for s, cantidad in estados.items():
            for h in (s, s+1):
                pendiente = Fraction(3**h, 2**j)
                if pendiente > factor:
                    assert pendiente <= Fraction(3, 2)*factor
                    medida = Fraction(cantidad, 3**h)
                    masa += medida
                    probabilidad += medida * pendiente**2
                else:
                    nuevos[h] += cantidad
        estados = nuevos
    restante = sum(Fraction(cantidad*3**s, 4**plazo)
                   for s, cantidad in estados.items())
    assert probabilidad+restante == 1
    assert 4*probabilidad <= 9*factor**2*masa <= 9*probabilidad
    return masa, probabilidad


def censo_ternario(factor, plazo):
    # Enumeración física inversa independiente, sólo hasta el primer cruce.
    mod = 3**plazo
    cubiertos = set()
    multiplicidad = Fraction()
    pila = [(0, 0, 0, 1)]
    while pila:
        j, s, resto, inverso = pila.pop()
        if 3**s > factor*2**j:
            cubiertos.update(range(resto % 3**s, mod, 3**s))
            multiplicidad += Fraction(1, 3**s)
        elif j < plazo:
            proximo = (inverso * pow(2, -1, mod)) % mod
            pila.append((j+1, s, resto, proximo))
            pila.append((j+1, s+1, (resto+3**s*proximo) % mod, proximo))
    return Fraction(len(cubiertos), mod), multiplicidad


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--factores", required=True, nargs="+", type=Fraction)
    opciones.add_argument("--plazo", required=True, type=int)
    opciones.add_argument("--cotejo", required=True, type=int)
    args = opciones.parse_args()
    if min(args.factores) < 1 or not 0 <= args.cotejo <= args.plazo:
        opciones.error("Se requiere K≥1 y 0≤cotejo≤plazo.")
    for k in args.factores:
        union, cotejo = censo_ternario(k,args.cotejo)
        assert union <= cotejo == masas(k,args.cotejo)[0]
        masa, probabilidad = masas(k,args.plazo)
        print("K",k,"t",args.cotejo,"unión",union,"suma",cotejo)
        print("t",args.plazo,"suma entre millonésimas",
              (masa*10**6).__floor__(),(masa*10**6).__ceil__(),
              "masa auxiliar de cruce por millón ≥",(probabilidad*10**6).__floor__())
