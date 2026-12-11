"""Compara el máximo ternario y su reloj por recursión y por palabras completas."""
import argparse
from collections import Counter
from fractions import Fraction

from cotejar_clase_completa import palabras


def tabla_por_palabras(h):
    modulo = 3**h
    tabla = [(Fraction(1),0)]*modulo
    for j in range(1,h+1):
        for s,b in palabras(j):
            potencia = 3**s
            ganancia = Fraction(potencia,2**j)
            if ganancia <= 1:
                continue
            resto = b*pow(2**j,-1,potencia)%potencia
            for y in range(resto,modulo,potencia):
                if ganancia > tabla[y][0]:
                    tabla[y] = ganancia,j
                elif ganancia == tabla[y][0]:
                    assert tabla[y][1] == j
    return tabla


def extender(h, anterior):
    modulo = 3**h
    salida = []
    defectos = Counter()
    marcas = Counter()
    for y in range(modulo):
        g,j = anterior[(2*y)%len(anterior)]
        par = g/2,j+1
        impar = Fraction(0),0
        if y%3 == 2:
            g,j = anterior[((2*y-1)//3)%len(anterior)]
            impar = 3*g/2,j+1
        mayor, menor = max(par,impar),min(par,impar)
        if par[0] == impar[0]:
            assert par[1] == impar[1]
        mejor = max((Fraction(1),0),mayor)
        salida.append(mejor)
        defectos[mayor[0],menor[0]] += 1
        # Comprobación con marcas para varios umbrales, incluida la identidad.
        for k in (Fraction(3,4),Fraction(1),Fraction(2),Fraction(3)):
            if mejor[0] > k:
                marcas[k,mejor[1]] += 1
            for rama in (par,impar):
                if rama[0] > k:
                    marcas[k,rama[1]] -= 1
            if menor[0] > k:
                marcas[k,menor[1]] += 1
            if mayor[0] < 1:
                if mayor[0] > k:
                    marcas[k,mayor[1]] += 1
                if k < 1:
                    marcas[k,0] -= 1
    assert not any(marcas.values())
    incremento = sum(n*(max(0,1-mayor**2)-menor**2)
                     for (mayor,menor),n in defectos.items())/modulo
    return salida,incremento


def ejecutar(hasta, cotejo):
    tabla = [(Fraction(1),0)]
    segundo = Fraction(1)
    ultimo = None
    for h in range(1,hasta+1):
        tabla, incremento = extender(h,tabla)
        if h <= cotejo:
            assert tabla == tabla_por_palabras(h)
        hist = Counter(g for g,_ in tabla)
        actual = sum(n*g**2 for g,n in hist.items())/len(tabla)
        assert actual-segundo == incremento and incremento >= 0
        assert ultimo is None or incremento <= ultimo
        if h == 10:
            z = Fraction(11,43)
            assert incremento/(z+z**3/3+z**5/5) < Fraction(690,1000)
        segundo, ultimo = actual,incremento
        print(f"h={h}: {len(hist)} ganancias máximas distintas; E[G_h²]−E[G_(h−1)²]={incremento}; "
              f"raíces con máximo >2: {sum(n for g,n in hist.items() if g>2)}/{len(tabla)}.")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--hasta',type=int,required=True)
    p.add_argument('--cotejo',type=int,required=True)
    args = p.parse_args()
    if args.hasta < 1 or not 0 <= args.cotejo <= args.hasta:
        p.error('Use 0≤cotejo≤hasta y un horizonte final positivo.')
    ejecutar(args.hasta,args.cotejo)
