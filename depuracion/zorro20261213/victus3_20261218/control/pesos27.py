"""Pesos superiores en billonésimas para los dos sitios a partir de 27."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import comb

from cota6 import contar_negativas


UNIDAD = 10**12
T = 27


def techo(x):
    return -(-x.numerator*UNIDAD//x.denominator)


def completa(l,plazo):
    # Parada en el primer cruce. Cuenta por resta binomial.
    anteriores = []
    saldo = Fraction(81,4**l)
    total = Fraction()
    for q in range(1,plazo+1):
        d = (9*3**q).bit_length()-1-l
        if d<q or d>plazo:
            continue
        nuevos = comb(d-1,q-1)-sum(n*comb(d-i-1,q-a-1) for i,a,n in anteriores)
        assert nuevos>=0
        if nuevos:
            anteriores.append((d,q,nuevos))
            saldo -= Fraction(nuevos*81*3**q,4**(l+d))
            total += Fraction(nuevos,3**q)
    assert 0<=saldo<=Fraction(81,4**l)-total
    return total+saldo


def pesos(margen,plazo,negativos):
    assert (margen,plazo,negativos)==(14,240,36)
    for l in range(4,margen+1):
        print("c",l,techo(completa(l,plazo)))
    for e in range(1,22):
        print("f",e,techo(Fraction(81,4**margen)*Fraction(16,15)**e))
    conteo = Counter(r for r,_,_ in contar_negativas(negativos-1))
    for i in range(negativos):
        print("n",i,conteo[i])
    for e in (20,21):
        corte = T+margen-e
        v = sum(Fraction(conteo[i],4**i) for i in range(corte,negativos))+Fraction(1,2**negativos)
        print("a",e,techo(81*4**(T-e)*Fraction(16,15)**e*v))


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    for nombre in ("margen","plazo","negativos"):
        p.add_argument("--"+nombre,type=int,required=True)
    pesos(**vars(p.parse_args()))
