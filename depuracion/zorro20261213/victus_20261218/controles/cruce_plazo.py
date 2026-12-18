"""Cruce exacto del piloto, el testigo de tres pasos y la primera caída.
Para el padre 212383. El umbral de altura de Banthia no se usa aquí.
"""
import argparse
import csv
from collections import Counter
from decimal import Decimal, getcontext
from fractions import Fraction
from pathlib import Path

getcontext().prec = 15
K = 3**14
U = K-991372
M = 589824
R = 212383


def decimal(x):
    return Decimal(x.numerator)/Decimal(x.denominator)


def grupos(datos):
    perfiles = (datos/'perfil_30.txt').read_text().strip()
    assert len(perfiles) == 2**14
    estado = Counter()
    for a, tipo in enumerate(perfiles):
        if tipo in '.=':
            continue
        n = R + M*a
        x = n
        w = 0
        for j in range(1,31):
            if x%2:
                w += 1
                x = 3*x+1
            x //= 2
            assert x>=n and 3**w >= 2**j
        if tipo == '-':
            estado[w,0,0] += 1
        else:
            # Un bit final 1 elige el derecho. Falta ese lado si sólo hay izquierdo.
            estado[w,x%3,int(tipo=='<')] += 1
    return estado


def umbrales(h):
    # (3**p).bit_length() > j equivale a 3**p > 2**j para j positivo.
    a = [0]
    potencia, p = 1, 0
    for j in range(1,h+1):
        if potencia.bit_length() <= j:
            potencia *= 3
            p += 1
        a.append(p)
        assert 3**(p-1)<2**j<potencia
    return a


def cruzar(estado,h,minimo):
    # El tipo 2 con un único lado queda pendiente hasta el primer par
    # y se decide justo después. Seguimos sólo la diagonal de impares sucesivos.
    assert h >= 33
    diagonales = [(w,b,k) for (w,c,b),k in estado.items() if c == 2]
    parcial_doble = 0
    for w,b,k in diagonales:
        # H-30 impares o H-31 impares seguidos de un par.
        # En ambos casos hay que promediar el lado que aún falta elegir.
        parcial_doble += k*(1+int(w+h-31 >= minimo[h]))
    f = [0]*minimo[h] + [1]*(h+1-minimo[h])
    for j in range(h,29,-1):
        # f[w] cuenta las palabras que pueden completar la ruta desde (j,w).
        if j >= 32:
            longitud = j-32
            for w,b,k in diagonales:
                if w+longitud >= minimo[j-1]:
                    parcial_doble += 2*k*f[w+longitud+b]
        if j == 33:
            ipp = 467*f[21]
        if j == 31:
            parcial_doble += 2*sum(k*f[w+b] for (w,c,b),k in estado.items() if c==1)
        if j == 30:
            parcial_doble += 2*sum(k*f[w] for (w,c,b),k in estado.items() if c==0)
            break
        f = [0]*minimo[j-1] + [f[i]+f[i+1] for i in range(minimo[j-1],j)]
    universo = 2**(h-16)
    for j in range(29,15,-1):
        f = [0]*minimo[j] + [f[i]+f[i+1] for i in range(minimo[j],j+1)]
    vivos = Fraction(f[11],universo)
    piloto = Fraction(parcial_doble*U,2*K*universo)
    extra = Fraction(ipp*U,K*universo)
    assert 0 < extra < piloto <= vivos
    return vivos,piloto,extra


def cola(largo,desde):
    total = coef = 1
    for j in range(1,largo-desde+1):
        coef = coef*(largo+1-j)//j
        total += coef
    return total


def verificar(datos,hasta,registro):
    estado = grupos(datos)
    with (datos/'cruce.csv').open() as f:
        referencia = {int(h):Fraction(int(n),int(d)) for h,n,d in list(csv.reader(f))[1:]}
    with (datos/'descensos.csv').open() as f:
        caidas = {int(h):Fraction(int(n),2**int(e)) for h,p,_,n,e in list(csv.reader(f))[1:] if int(p)==11}
    minimo = umbrales(hasta)
    print('H,sin_caida,sin_caida_ni_piloto,ganancia_IPP,restante_union,porcentaje_del_hueco_cubierto_por_IPP')
    for h in sorted((set(referencia)|{hasta})-{30}):
        if h>hasta:
            continue
        v,p,e = cruzar(estado,h,minimo)
        assert (h not in referencia or referencia[h]==p) and (h not in caidas or v==caidas[h])
        print(h,*(f'{decimal(x):.10E}' for x in (v,p,e,p-e,100*e/p)),sep=',',flush=True)
        if h == hasta and registro is not None:
            registro.write_text("".join(f"{x.numerator} {x.denominator}\n" for x in (v,p,e,p-e)),encoding="ascii")
        if h == 33:
            assert e==Fraction(1770675799,626913312768)
    if hasta==8192:
        s = Fraction(467*U*cola(8159,5143),K*cola(8176,5153))
        print('% de la criba de peso cubierto por IPP tras excluir el piloto, sobre toda la criba', decimal(100*s))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Ejecutar sin -O')
    parser = argparse.ArgumentParser()
    parser.add_argument('--paquete',type=Path,required=True)
    parser.add_argument('--hasta',type=int,choices=[33,640,8192],required=True)
    parser.add_argument('--registro',type=Path)
    args = parser.parse_args()
    verificar(args.paquete/'datos',args.hasta,args.registro)
