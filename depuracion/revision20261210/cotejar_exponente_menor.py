"""Verifica los soportes de longitudes consecutivas y los extremos de la variación."""
import argparse
from collections import defaultdict
from fractions import Fraction
from math import exp, log
from cotejar_clase_completa import palabras, fisico


def soportes(h):
    por_peso = defaultdict(dict)
    for s,b in palabras(h):
        r = b*pow(2**h,-1,3**s) % 3**s
        por_peso[s][r] = max(b,por_peso[s].get(r,-1))
    return por_peso


def recuento_fisico(h):
    total = 0
    for n in range(2**(h+2), 2**(h+2)+2**h):
        y,s = fisico(n,h)
        padres = [(y,0)]
        fallo = False
        for i in range(h+1):
            if any(z<n and u==s for z,u in padres):
                fallo = True
                break
            padres = ([(2*z,u) for z,u in padres] +
                      [((2*z-1)//3,u+1) for z,u in padres if z%3==2 and u<s])
        total += not fallo
    return total


def entropia(x):
    if x in (0,1):
        return 0.
    return -x*log(x)-(1-x)*log(1-x)


def variacion():
    bajo, alto = .5, .75
    for _ in range(55):
        b=(bajo+alto)/2
        if entropia(b)>b*log(3):
            bajo=b
        else:
            alto=b
    critico=(bajo+alto)/2
    a=log(critico/(1-critico))/log(3)
    p0=-a/(1+a)
    print(f"b₀≈{critico:.12f}, θ≈{3**critico/2:.12f}, p₀≈{p0:.12f}.")
    for p in (-1,-.75,-.5,p0,-.25,-.1,0):
        formula=(entropia(critico) if p<=p0 else (1+p)*log(1+3**(-p/(1+p))))-log(2)
        malla=max(entropia(t/2000)-log(2)+p*max(0,entropia(t/2000)-t*log(3)/2000)
                  for t in range(2001))
        assert -.000000001 <= formula-malla < .001
        print(f"  p={p:.6f}, tasa de la raíz≈{exp(formula):.9f}.")


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--horizontes',type=int,nargs='+',required=True)
    ap.add_argument('--fisico-hasta',type=int,required=True)
    args=ap.parse_args()
    if min(args.horizontes) < 1 or args.fisico_hasta < 0:
        ap.error('Use horizontes positivos y tope físico no negativo.')
    for h in args.horizontes:
        actual,anterior=soportes(h),soportes(h-1)
        nueva=sum(len(d.keys()-anterior[s].keys()) for s,d in actual.items())
        total=sum(map(len,actual.values()))
        assert all(d.keys() <= actual[s].keys() for s,d in anterior.items())
        assert nueva==total-sum(map(len,anterior.values()))
        if h<=args.fisico_hasta:
            assert nueva==recuento_fisico(h)
        print(f"h={h}, sin menor equilibrado {Fraction(total,2**h)}, sin menor a peso igual {Fraction(nueva,2**h)}.")
    variacion()
