"""Acota la densidad de visitas al primer paso de un múltiplo impar de tres."""

import argparse
from collections import Counter
from fractions import Fraction
from math import comb

from cola_predecesoras import cobertura


def clases(b):
    mod = 3**b
    largo = (mod//3).bit_length()-1
    inversas = [pow(2, -j, mod) for j in range(largo+1)]
    divisores = [3**s for s in range(b+1)]
    restos = [set() for _ in divisores]
    pila = [(0, 0, 0)]
    while pila:
        j, s, r = pila.pop()
        if divisores[s] > 3*2**j:
            if r % 9 == 1:
                restos[s].add(r % divisores[s])
            continue
        if 3*2**(j+b-s) >= mod:
            continue
        pila.append((j+1, s, r))
        if s < b:
            rr = (r+divisores[s]*inversas[j+1]) % mod
            if s+1 < 2 or rr % 9 == 1:
                pila.append((j+1, s+1, rr))
    return restos


def multiplicidades(b, plazo):
    # El tercer impar y los posteriores no cambian el residuo terminal mod 9.
    vivos = {(0, 0): 1}
    masa = Fraction()
    cuentas = {}
    for j in range(1, plazo+1):
        nuevos = Counter()
        inv = pow(2, -j, 9)
        for (s,r), cantidad in vivos.items():
            nuevos[s,r] += cantidad
            h = s+1
            rr = (r + pow(3,s,9)*inv) % 9
            if h >= 2 and rr != 1:
                continue
            if 3**h > 3*2**j:
                cuentas[j,h] = cuentas.get((j,h),0) + cantidad
                if h > b:
                    masa += Fraction(cantidad,3**h)
            else:
                nuevos[h,rr] += cantidad
        vivos = nuevos
    # Para un cruce tardío, 9 por condicionar a 1 mod 9 y 1/9 por P>3.
    resto = sum(Fraction(c*3**s,4**plazo) for (s,_),c in vivos.items())
    return masa, resto, cuentas


def por_resta(plazo):
    cruces = {}
    for j in range(1,plazo+1):
        h = 1
        while 3**h <= 3*2**j:
            h += 1
        if h>j or 3**(h-1)>3*2**(j-1):
            continue
        total = 0
        for segundo in range(2,j-h+3):
            libres = comb(j-segundo, h-2)
            for primero in range(1,segundo):
                if (pow(2,-primero,9)+3*pow(2,-segundo,9)) % 9 == 1:
                    total += libres
        total -= sum(n*comb(j-i,h-s) for (i,s),n in cruces.items() if 0<=h-s<=j-i)
        if total:
            assert total > 0
            cruces[j,h] = total
    return cruces


if __name__ == "__main__":
    opciones = argparse.ArgumentParser(description=__doc__)
    opciones.add_argument("--impares", required=True, type=int)
    opciones.add_argument("--plazo", required=True, type=int)
    args = opciones.parse_args()
    if args.impares < 2 or 2**args.plazo < 3**args.impares:
        opciones.error("Se requiere b≥2 y un plazo que cubra el censo de b impares.")
    cubiertas = clases(args.impares)
    inferior = 9*cobertura(cubiertas,args.impares)[1]
    masa, resto, cuentas = multiplicidades(args.impares,args.plazo)
    assert cuentas == por_resta(args.plazo)
    superior = inferior+9*masa+resto
    print("impares",args.impares,"bits",args.plazo,"visitas al primer sitio por millón",
          (10**6*inferior).__floor__(),(10**6*superior).__ceil__())
    print("masa comprobada",inferior,"cola final por 10^10 ≤",(10**10*resto).__ceil__())
