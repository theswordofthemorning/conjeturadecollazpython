"""Visitas altas de reloj uno. Resolver el signo antes de aplicar la tabla."""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import csv


def puntos(a, b, c):
    if a<b:
        par = 0,0
    elif 2*a<3*b:
        par = 1,29
    elif a<2*b:
        par = 2,2
    elif 3*a<8*b:
        par = 18,4
    elif a<3*b:
        par = 20,6
    elif a<4*b:
        par = 7,7
    elif a<6*b:
        par = 5,12
    elif a<8*b:
        par = 6,6
    else:
        par = 5,5
    return par[c-1]


def preparar(w, z, s):
    a = 3**(w+s)
    b = 2**(47+z)
    assert a>2*b
    if z==0:
        return F(puntos(a,b,2),29)
    pago = F(0)
    cola = F(1)
    while a<8*b:
        cola /= 2
        pago += cola*puntos(a,b,2)
        a *= 3
        b *= 2
    return (pago+5*cola)/29


def fisico(w, z, s):
    # Recorrer todas las paridades físicas necesarias para el régimen
    # constante. No leer como elección nueva un signo que ya está fijado.
    puntos2 = [0,29,2,4,6,7,12,6,5]
    cotas = [F(1),F(3,2),F(2),F(8,3),F(3),F(4),F(6),F(8)]
    vistos = 0
    total = 0
    for t in range(64):
        x = 1+z+3*t
        h = F(3**w,2**46)
        for i in range(6):
            b = x%2
            decide = x%3==1
            if decide and b!=s:
                break
            h *= F(1+2*b,2)
            x = (3*x+1)//2 if b else x//2
            assert h>1
            if decide:
                assert x%3==2 and h>2
                total += puntos2[sum(h>=v for v in cotas)]
                vistos += 1
                break
        else:
            # Tras al menos cinco impares, 0s puede acabar ahora o más tarde.
            # El signo aún no leído divide cada progresión por la mitad si
            # el último sitio aún tiene resto 2. En resto 1, el siguiente
            # bit sigue siendo libre y fija el signo.
            assert z==1 and h*F(3**s, 2 if x%3==1 else 4)>8
            total += F(5,2)
            vistos += F(1,2)
    assert vistos==32
    return total/(29*F(vistos))


def porcentaje(q):
    a,b = divmod(100*q.numerator*10**18//q.denominator,10**18)
    return f"{a},{b:018d}"


def comprobar(tabla):
    grupos = Counter()
    entrada = 0
    ganancia = F(0)
    with tabla.open() as f:
        for a in csv.DictReader(f):
            w,z,s,n,k,_,_ = map(int,a.values())
            q = preparar(w,z,s)
            assert q==fisico(w,z,s) and q>=F(5,29)
            assert w+s>=31
            grupos[min(w+s,33),z,q] += n-k
            entrada += n-k
            ganancia += q*(n-k)
    assert entrada==5536717434495277599-58847847009
    N = 589824*2**31*3**14
    for (v,z,q),masa in sorted(grupos.items()):
        print("w+s (33 incluye los mayores)",v,"z",z,"fracción",q,"unidades",masa)
    cubierto = 1-(entrada-ganancia)/N
    anterior = F(242633113530580052518345372469431,242854698177687258142839404494848)
    print("Sobre el resto tras las cinco",ganancia/entrada,"porcentaje",porcentaje(ganancia/entrada))
    print("Piso global",cubierto,"porcentaje truncado",porcentaje(cubierto))
    print("Aumento de pisos respecto a F4-44",cubierto-anterior)
    print("Porcentaje en los padres",porcentaje(1-(1-cubierto)*F(589824,6800)))


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--tabla",required=True,type=Path)
    o = p.parse_args()
    comprobar(o.tabla)
