"""Compara la clasificación por palabras con órbitas y desplazamientos enteros."""
import argparse
from collections import defaultdict
from fractions import Fraction
from math import comb


def palabras(h):
    nivel = [(0,0)]
    for j in range(h):
        nivel = nivel + [(s+1,3*b+2**j) for s,b in nivel]
    return nivel


def fisico(x, h):
    s = 0
    for _ in range(h):
        if x % 2:
            x = 3*x+1
            s += 1
        x //= 2
    return x,s


def cotejar(h, radio_fisico):
    familias = defaultdict(list)
    for s,b in palabras(h):
        familias[s,b%(3**s)].append(b)
    modulo = 2**h
    distribucion = []
    expectativa_numerador = sum(len(familia)**2 for familia in familias.values())
    suma_aditivos = Fraction(0)
    rangos_positivos = 0
    residuos = set()
    for (s,_), familia in familias.items():
        potencia = 3**s
        orden = sorted(familia)
        assert len(set(orden)) == len(orden)
        for rango,b in enumerate(orden):
            x = modulo + (-b*pow(potencia,-1,modulo))%modulo
            assert x%modulo not in residuos
            residuos.add(x%modulo)
            distribucion.append(len(orden))
            rangos_positivos += rango
            suma_aditivos += Fraction(b,potencia)
            radio = (b-orden[0])//potencia
            assert rango <= radio <= Fraction(b,potencia)
            if h <= radio_fisico:
                destino = fisico(x,h)
                calculados = {(b-c)//potencia for c in orden}
                reales = {d for d in range(-modulo,modulo+1) if fisico(x+d,h) == destino}
                assert calculados == reales
    assert len(residuos) == modulo
    assert expectativa_numerador == modulo+2*rangos_positivos
    media = Fraction(expectativa_numerador,modulo)
    assert 1+2*suma_aditivos/modulo == Fraction(4,3)**h
    inferior = sum(Fraction(comb(h,s)**2,3**s) for s in range(h+1))/modulo
    assert inferior <= media <= Fraction(4,3)**h
    print(f"h={h}: {len(familias)} clases; tamaño medio por semilla {media}; "
          f"mediana inferior {sorted(distribucion)[(modulo-1)//2]}; máximo {max(distribucion)}.")


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--horizontes", nargs="+", type=int, required=True)
    p.add_argument("--fisico-hasta", type=int, required=True)
    args = p.parse_args()
    if min(args.horizontes) < 0 or args.fisico_hasta < 0:
        p.error("Los horizontes deben ser no negativos.")
    for h in args.horizontes:
        cotejar(h,args.fisico_hasta)
