"""Verifica la distribución exacta del centro de un tramo estacionario de exponentes."""
import argparse
from collections import Counter
from fractions import Fraction

from construir_visita_cuarto import etiqueta


def tramo_central(h, u):
    central, p = etiqueta(3**h*u-1, h)
    lados = []
    for signo in (-1, 1):
        largo = 0
        for d in range(1, h+1):
            j = signo*d
            valor, q = etiqueta(3**(h-j)*u-1, h)
            if (valor, q-j) != (central, p):
                break
            largo = d
        lados.append(largo)
    return sum(lados)+1, lados[0]


def ley_tramo(h, bits, resto):
    representantes = range(resto if resto else 2**bits, 2**h+1, 2**bits)
    return Counter(tramo_central(h, u) for u in representantes)


def verificar(h, bits):
    modulo = 2**h
    completa = ley_tramo(h, 0, 0)
    tamanos = set(s for s, _ in completa)
    for s in tamanos:
        assert len({completa[s, a] for a in range(s)}) == 1
    aristas = sum(etiqueta(2*y, h+1) != etiqueta(2*y+1, h+1) for y in range(modulo))
    reciproco = sum(Fraction(cuenta, s) for (s, _), cuenta in completa.items())
    assert sum(completa.values()) == modulo and reciproco == aristas
    assert sum(cuenta for (s, a), cuenta in completa.items() if a == 0) == aristas
    print(f"h={h}, {modulo} clases; longitudes={sorted(tamanos)}; E[1/S]={reciproco/modulo}.")
    k = min(bits, h)
    periodo = 1
    while pow(3, periodo, 2**k) != 1 % 2**k:
        periodo += 1
    reconstruida = Counter()
    for resto in range(2**k):
        local = ley_tramo(h, k, resto)
        reconstruida.update(local)
        for s in {largo for largo, _ in local}:
            for a in range(max(0, s-periodo)):
                assert local[s, a] == local[s, a+periodo]
    assert completa == reconstruida
    print(f"  En cada una de {2**k} clases iniciales: igualdad exacta de masas "
          f"a posiciones congruentes módulo {periodo}.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--horizontes", type=int, nargs="+", required=True)
    p.add_argument("--bits", type=int, required=True)
    args = p.parse_args()
    if min(args.horizontes) < 1 or args.bits < 0:
        p.error("Se requieren horizontes positivos y un número no negativo de bits.")
    for h in args.horizontes:
        verificar(h, args.bits)
