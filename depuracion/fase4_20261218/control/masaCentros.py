"""Cota para la densidad de encuentros antes de salir de la racha."""
from argparse import ArgumentParser
from fractions import Fraction
import sys
from functools import lru_cache


def trayectoria(n,k):
    impares=0
    for _ in range(k):
        n,b=divmod(n,2)
        if b:
            n=3*n+2
            impares+=1
    return n,impares


@lru_cache(maxsize=32768)
def llega(m,s):
    # Se consumen todos los impares contiguos de F mediante v2(m-1).
    # Al llegar a 1 no queda disponible ningún par nuevo.
    for _ in range(s):
        if m<=1:
            return False
        n=m-1
        h=(n&-n).bit_length()-1
        m=((n>>h)*3**h+1)//2
    return m==1


def cuenta(B,alto,paso):
    c=3**B
    tope=1<<paso
    tabla=[trayectoria(i,paso) for i in range(tope)]
    bloques=[(z,w,3**w) for z,w in tabla]
    pot=[3**i for i in range(alto+2)]
    cuantos=[0]*(alto+1)
    for r in range(1,(1<<alto)//c+1,2):
        if r%20000000==1:
            print("centro",r,file=sys.stderr,flush=True)
        # Primer L tal que 2^L>3^B*r.
        minimo=(r*c).bit_length()
        j=0
        z=r
        w=0
        while j+paso<minimo:
            q,a=divmod(z,tope)
            u,p,coef=bloques[a]
            z=u+coef*q
            w+=p
            j+=paso
        for L in range(j+1,alto+1):
            z,b=divmod(z,2)
            if b:
                z=3*z+2
                w+=1
            s=w-B
            if L>=minimo and s>0 and z<pot[s] and llega(pot[s]-z,s):
                cuantos[L]+=1
    return cuantos


def informe(B,alto,paso):
    c=3**B
    assert c<1<<alto
    datos=cuenta(B,alto,paso)
    if not any(datos):
        raise ValueError("El control no incluye aún ningún centro.")
    print("exponente",B,"primer L",next(i for i,n in enumerate(datos) if n))
    suma=Fraction()
    print("L,centros_impares,acumulado_num,acumulado_den,techo_num,techo_den,por_millon")
    for L,k in enumerate(datos):
        if not k and not suma:
            continue
        a=Fraction(c,1<<L)
        suma+=k*a*a
        b=a/2
        total=suma+b+2*b*b/3
        print(L,k,suma.numerator,suma.denominator,total.numerator,total.denominator,
              f"{float(total*10**6):.12f}",sep=",")


if __name__=="__main__":
    p=ArgumentParser(description=__doc__)
    p.add_argument("--exponente",type=int,required=True)
    p.add_argument("--alto",type=int,required=True)
    p.add_argument("--paso",type=int,required=True)
    op=p.parse_args()
    assert 0<op.exponente and 0<op.alto and 1<=op.paso<=16
    informe(op.exponente,op.alto,op.paso)
