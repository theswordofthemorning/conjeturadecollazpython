"""Verifica por raíz y por prefijo las medidas finitas del perfil de precisión."""
import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations

from cotejar_cola_ganancia import tabla_por_palabras
from cotejar_decodificacion import niveles


def cotejar(h, r, k, leyes, tablas):
    modulo = 3**r
    total = 3**h
    altas, hasta_r = Counter(), Counter()
    for y,(g,j) in enumerate(tablas[h]):
        if g>k:
            altas[y%modulo] += 1
            if g*2**j >= modulo:
                hasta_r[y%modulo] += 1
    prefijos = Counter()
    directa = Counter()
    for t in range(r,h+1):
        for antes in combinations(range(1,t),r-1):
            fechas = antes+(t,)
            numerador = sum(3**i*2**(t-j) for i,j in enumerate(fechas))
            z = numerador*pow(2**t,-1,modulo)%modulo
            g = Fraction(modulo,2**t)
            masa = Fraction(modulo,4**t)
            assert masa == g**2/modulo
            # La palabra exacta está contenida en el residuo incluso si hay empates.
            assert modulo*leyes[r][z]/g**2 == leyes[r][z]/masa >= 1
            hijas = tablas[h-t]
            exitos = sum(1 for valor,_ in hijas if g*valor>k)
            prefijos[z] += Fraction(exitos,len(hijas)*modulo)
            for y in range(z,total,modulo):
                hijo = (2**t*y-numerador)//modulo
                if g*hijas[hijo%len(hijas)][0] > k:
                    directa[z] += Fraction(1,total)
    assert directa == prefijos
    for z in range(modulo):
        assert Fraction(hasta_r[z],total) <= prefijos[z]
    masa = sum(altas.values())
    if masa:
        variacion = sum(abs(Fraction(altas[z],masa)-leyes[r].get(z,0)) for z in range(modulo))/2
        detector = [z for z,prob in leyes[r].items() if modulo*prob>k**2]
        assert sum(altas[z] for z in detector) <= len(detector)*3**(h-r)
        assert len(detector)*k**2 <= modulo
        print(f'h={h}, r={r}, K={k}: TV truncada={float(variacion):.6f}, '
              f'masa alta={masa}/{total}, exceso de prefijos={sum(prefijos.values())-Fraction(sum(hasta_r.values()),total)}.')
    else:
        print(f'h={h}, r={r}, K={k}: sin raíces que excedan el umbral.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--horizonte', type=int, required=True)
    ap.add_argument('--impares', nargs='+', type=int, required=True)
    ap.add_argument('--umbrales', nargs='+', type=Fraction, required=True)
    args = ap.parse_args()
    if min(args.impares)<1 or max(args.impares)>args.horizonte or min(args.umbrales)<1:
        ap.error('Use 1≤impares≤horizonte y umbrales de al menos uno.')
    distribuciones,_ = niveles(max(args.impares),Fraction(3,4))
    tablas = [tabla_por_palabras(h) for h in range(args.horizonte+1)]
    for nivel in args.impares:
        for umbral in args.umbrales:
            cotejar(args.horizonte,nivel,umbral,distribuciones,tablas)
