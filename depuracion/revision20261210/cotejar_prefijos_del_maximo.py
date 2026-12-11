"""Calcula ganancias extremas usando los prefijos directos que sobreviven al descenso."""
import argparse
from fractions import Fraction
from functools import lru_cache
from cotejar_maximo_inverso import maximo_inverso


@lru_cache(maxsize=None)
def tabla_bloques(k):
    tabla = []
    for x in range(1<<k):
        peso = aditivo = 0
        for j in range(k):
            if x%2:
                x = (3*x+1)//2
                peso += 1
                aditivo = 3*aditivo+(1<<j)
            else:
                x //= 2
        tabla.append((peso,aditivo))
    return tabla


def reconocedor(potencias, k=9):
    modulo = 1<<k
    mascara = modulo-1
    tabla = tabla_bloques(k)
    inversas = [-pow(q,-1,modulo)%modulo for q in potencias]

    def reconocer(b,r,h):
        while h>=k and b>0 and r:
            peso,aditivo = tabla[((b&mascara)*inversas[r])&mascara]
            if peso>r:
                return False
            r -= peso
            b = (b-potencias[r]*aditivo)>>k
            h -= k
        for _ in range(h):
            if b<=0 or r==0:
                break
            if b%2:
                r -= 1
                b -= potencias[r]
            b //= 2
        return b==0 and r==0
    return reconocer


@lru_cache(maxsize=None)
def supervivientes(largo, proporcion):
    residuos = []
    for x in range(1<<largo):
        z = x
        q = 1
        for h in range(1,largo+1):
            if z%2:
                q *= 3
                z = (3*z+1)//2
            else:
                z //= 2
            if q*proporcion.denominator < proporcion.numerator<<h:
                break
        else:
            residuos.append(x)
    return residuos


def aditivos_del_par(r,h,q,b0,superior,proporcion,reconocer,cuenta):
    inferior = q-(1<<r)
    cantidad = 1+(superior-inferior)//q
    largo = min(r,(cantidad-1).bit_length())
    modulo = 1<<largo
    inicio = (inferior-b0+q-1)//q
    fin = (superior-b0)//q
    base = (-b0*pow(q,-1,modulo)-inicio)%modulo
    for u in supervivientes(largo,proporcion):
        for k in range(inicio+(base-u)%modulo,fin+1,modulo):
            b = b0+k*q
            if cuenta is not None:
                cuenta[0] += 1
            if reconocer(b,r,h):
                yield h,r,b


def candidatos_filtrados(x,potencias,minimo,proporcion,cuenta=None,techo=None):
    reconocer = reconocedor(potencias)
    superior = 0
    for r,q in enumerate(potencias):
        h = r
        if techo is not None:
            # Mínimo h con q≤2^h·techo.
            cociente = (q*techo.denominator+techo.numerator-1)//techo.numerator
            h = max(h,(cociente-1).bit_length())
        b0 = ((x%q)<<h)%q
        while q*minimo.denominator >= minimo.numerator<<h:
            yield from aditivos_del_par(r,h,q,b0,superior,proporcion,reconocer,cuenta)
            h += 1
            b0 = (2*b0)%q
        ultima = (q*proporcion.denominator//proporcion.numerator).bit_length()-1
        superior = 3*superior+(1<<ultima)


def resolver(x,s,proporcion,cuenta=None):
    if s<0 or not 0<proporcion<=1:
        raise ValueError('Se requiere s≥0 y proporción en (0,1].')
    pot = [3**r for r in range(s+1)]
    reconocer = reconocedor(pot)
    m = Fraction(1)
    altas = [(0,0,0)]
    superior = 0
    for r in range(1,s+1):
        q = pot[r]
        superior = 3*superior+(1<<(pot[r-1].bit_length()-1))
        razon = q*m.denominator//m.numerator
        h = razon.bit_length()-1
        if h<r or 2*q*m.denominator > (3*m.numerator)<<h:
            continue
        b0 = ((x%q)<<h)%q
        nuevas = list(aditivos_del_par(r,h,q,b0,superior,Fraction(1),reconocer,cuenta))
        if nuevas:
            m = Fraction(q,1<<h)
            altas = nuevas
    if proporcion==1:
        return m,set(altas)
    return m,set(candidatos_filtrados(x,pot,m*proporcion,proporcion,cuenta,m))


def contar_original(x,s,minimo,proporcion):
    total = 0
    for r in range(s+1):
        q = 3**r
        limite = r*q*proporcion.denominator//(3*proporcion.numerator)
        h = r
        b0 = ((x%q)<<r)%q
        while q*minimo.denominator>=minimo.numerator<<h:
            total += max(0,1+(limite-b0)//q)
            b0 = 2*b0%q
            h += 1
    return total


if __name__=='__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--grados',nargs='+',type=int,required=True)
    ap.add_argument('--rampa',action='store_true')
    args = ap.parse_args()
    for s in args.grados:
        for x in range(3**s):
            for a in (Fraction(1),Fraction(1,2),Fraction(1,5)):
                assert resolver(x,s,a,[0])==maximo_inverso(x,s,a)
        print(f'Grado {s}: {3**s} raíces, tres fracciones, coincidencia de las listas completas.')
    if args.rampa:
        s=151
        x=-pow(2,-90,3**s)%(3**s)
        for a in (Fraction(1),Fraction(1,16)):
            cuenta=[0]
            m,altas=resolver(x,s,a,cuenta)
            assert (m,altas)==maximo_inverso(x,s,a)
            original=contar_original(x,s,Fraction(1),Fraction(1))+contar_original(x,s,m*a,a)
            print(f'Grado 151, α={a}, máximo {m}, {len(altas)} palabras; '
                  f'{cuenta[0]} pruebas de aditivo frente a {original}.')
