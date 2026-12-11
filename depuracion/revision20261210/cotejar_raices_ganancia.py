"""Coteja los residuos de llegada y la ley conjunta de fecha y raíz de prefijo."""
import argparse
from collections import Counter
from fractions import Fraction


def cotejar(r, tope, p):
    if r > tope:
        raise ValueError('Se requiere r≤tope.')
    modulo = 3**r
    fechas = Counter()
    masas = Counter()
    multiplicidades = Counter()
    for n in range(r,tope+1):
        for bajo in range(2**(n-1)):
            if bajo.bit_count() != r-1:
                continue
            inversa = bajo+2**(n-1)
            s = resto = 0
            for j in range(n):
                if (inversa >> j) & 1:
                    resto += 3**s*pow(2**(j+1),-1,modulo)
                    s += 1
            resto %= modulo
            b = 0
            for j in range(n):
                if (inversa >> (n-1-j)) & 1:
                    b = 3*b+2**j
            assert resto == b*pow(2**n,-1,modulo)%modulo
            peso = p**r*(1-p)**(n-r)
            fechas[resto,n] += peso
            masas[resto] += peso
            multiplicidades[resto,n] += 1
    for (resto,n), prob in fechas.items():
        # La truncación condiciona únicamente a t_r≤tope; la identidad de
        # desintegración usa las masas del mismo evento finito.
        condicional = prob/masas[resto]
        assert masas[resto]*condicional/multiplicidades[resto,n] == p**r*(1-p)**(n-r)
    print(f"r={r}, t≤{tope}: {len(masas)} residuos, {sum(multiplicidades.values())} palabras, "
          f"masa cubierta {sum(masas.values())}.")


if __name__ == '__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--impares',nargs='+',type=int,required=True)
    ap.add_argument('--tope',type=int,required=True)
    ap.add_argument('--sesgo',type=Fraction,required=True)
    args=ap.parse_args()
    if min(args.impares)<1 or max(args.impares)>args.tope or not 0<args.sesgo<1:
        ap.error('Use 1≤impares≤tope y un sesgo entre cero y uno.')
    for r in args.impares:
        cotejar(r,args.tope,args.sesgo)
