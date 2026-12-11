"""Contrasta los recuentos por desplazamiento con las leyes binomiales y los levantamientos."""
import argparse
from collections import Counter
from fractions import Fraction
from math import comb


def paso(x):
    return (3*x+1)//2 if x%2 else x//2


def recorrido(x, pasos):
    peso = 0
    for _ in range(pasos):
        peso += x%2
        x = paso(x)
    return x, peso


def media_bloque(k, inicio):
    modulo = 2**k
    pesos = [recorrido(x, k)[1] for x in range(modulo)]
    histograma = Counter()
    salidas = []
    for d in range(inicio, inicio+modulo):
        diferencias = Counter(pesos[(x+d)%modulo]-p for x,p in enumerate(pesos))
        histograma.update(diferencias)
        salidas.append(sum(abs(z)*n for z,n in diferencias.items()))
    assert all(histograma[z] == comb(2*k, k+z) for z in range(-k,k+1))
    assert sum(salidas) == k*comb(2*k,k)
    for umbral in (Fraction(0), Fraction(1,4), Fraction(1,2), Fraction(1)):
        bajos = sum(m <= umbral*modulo for m in salidas)
        maximo = Fraction(2*(2*int(2*umbral)+1)*comb(2*k,k),modulo**2)
        assert Fraction(bajos,modulo) <= maximo
    print(f"k={k}, bloque desde {inicio}, E|diferencia|={Fraction(sum(salidas),modulo**2)}.")


def prefijos_comunes(k, v):
    for x in range(2**k):
        primero, cuenta = recorrido(x,k)
        segundo, otra = recorrido(x+2**k*v,k)
        assert cuenta == otra and segundo-primero == 3**cuenta*v
    print(f"k={k}, parte impar {v}, {2**k} prefijos comunes cotejados.")


def mezcla(k, v):
    longitud = (k.bit_length()-1)//2
    if longitud < 3:
        raise ValueError("Se requiere k≥64 para el cotejo de mezcla.")
    modulo = 2**longitud
    periodo = modulo//4
    assert pow(3,periodo,modulo) == 1 and pow(3,periodo//2,modulo) != 1
    masas = Counter()
    numero = 1
    for s in range(k+1):
        masas[(v*pow(3,s,modulo))%modulo] += numero
        numero = numero*(k-s)//(s+1)
    assert sum(masas.values()) == 2**k and len(masas) == periodo
    techo = Fraction(1,periodo) + 2*Fraction(comb(k,k//2),2**k)
    assert Fraction(max(masas.values()),2**k) <= techo
    print(f"k={k}, módulo {modulo}, {periodo} residuos; cada uno cumple 1/P+2 veces la masa modal.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, nargs="+", required=True)
    p.add_argument("--mezcla", type=int, nargs="+", required=True)
    args = p.parse_args()
    if min(args.bits) < 1 or min(args.mezcla) < 64:
        p.error("Se requieren bits positivos y plazos de mezcla de al menos 64.")
    for k in args.bits:
        for inicio in (0, 3**(k+2)+2):
            media_bloque(k, inicio)
        for v in (-5, 1, 9):
            prefijos_comunes(k, v)
    for k in args.mezcla:
        mezcla(k, 5)
