"""Compara las fibras por concatenación física y certifica las cotas de dos tasas."""
import argparse
from collections import Counter, defaultdict
from math import isqrt
from cotejar_clase_completa import palabras


def fibras(longitud):
    conteo = Counter()
    for s,b in palabras(longitud):
        conteo[s,b%3**s] += 1
    return conteo


def por_origen(longitud):
    modulo = 2**longitud
    conteo = Counter()
    for x in range(modulo,2*modulo):
        y, s = x, 0
        for _ in range(longitud):
            if y % 2:
                y = 3*y+1
                s += 1
            y //= 2
        conteo[s,(modulo*y)%3**s] += 1
    return conteo


def grupos(conteo):
    datos = defaultdict(list)
    for (s,_), n in conteo.items():
        datos[s].append(n)
    return datos


def revisar_bloques(h, k):
    primero, segundo = palabras(h), palabras(k)
    concatenados = Counter()
    por_pesos = defaultdict(Counter)
    for s,a in primero:
        for t,b in segundo:
            residuo = (3**t*a+2**h*b)%3**(s+t)
            concatenados[s+t,residuo] += 1
            por_pesos[s,t][residuo] += 1
    assert concatenados == por_origen(h+k)
    izquierda, derecha = grupos(fibras(h)),grupos(fibras(k))
    for (s,t), datos in por_pesos.items():
        assert len(datos) >= len(izquierda[s])*len(derecha[t])
        for q in (2,3,4):
            assert sum(n**q for n in datos.values()) <= (
                sum(n**q for n in izquierda[s])*sum(n**q for n in derecha[t]))
    print(f"Bloques {h}+{k}: {len(concatenados)} fibras; todos los repartos y q=2,3,4.")


def certificado(h):
    datos = grupos(fibras(h))
    mejor, s = max((len(v),s) for s,v in datos.items())
    escala = 2**20
    suma = 0
    for v in datos.values():
        potencia = sum(n*n for n in v)
        suma += isqrt(escala**2*potencia-1)+1
    if h == 18:
        assert (856*2)**h < 1000**h*mejor
        assert suma**2*200**h < escala**2*2**h*263**h
    print(f"h={h}, mejor soporte={mejor} en s={s}, V(2)≤{suma}/{escala}.")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--bloques', type=int, nargs='+', required=True)
    p.add_argument('--horizonte', type=int, required=True)
    args = p.parse_args()
    if min(args.bloques)<0 or args.horizonte<1:
        p.error('Se requieren bloques no negativos y horizonte positivo.')
    for h in args.bloques:
        for k in args.bloques:
            revisar_bloques(h,k)
    certificado(args.horizonte)
