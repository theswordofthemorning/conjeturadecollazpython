"""Mínimo de la masa de visitas de un paso antes de caer debajo de uno."""
from argparse import ArgumentParser
from fractions import Fraction


def fronteras(B, L):
    # Los cambios se producen al alcanzar las pendientes 1 o 3/2.
    f = {B}
    for l in range(L+1):
        for a in range(l+1):
            x = Fraction(2**l,3**a)
            for y in (x,3*x/2):
                if B < y < 2*B:
                    f.add(y)
    return sorted(f)


def vivos(x, L):
    # Cada fila contiene los aciertos extendidos hasta un plazo común.
    P,Q = x.numerator,x.denominator
    tres = [3**i for i in range(L+1)]
    sal = [0]*(L+2)
    uno, dos = sal,sal
    for l in reversed(range(L+1)):
        a = [0]*(l+1)
        b = [0]*(l+1)
        for v in range(l+1):
            y = P*tres[v]
            z = Q<<l
            if y<z:
                continue
            a[v] = dos[v]+dos[v+1]
            b[v] = 1<<(L-l) if 2*y<3*z else uno[v]+dos[v+1]
        uno,dos = a,b
    return uno[0],dos[0]


def minimo(B, L):
    f = fronteras(B,L)
    pares = [(vivos(x,L),x) for x in f]
    print("Base",B,"plazo",L,"franjas",len(f))
    for i in (0,1):
        m,x = min((a[i],x) for a,x in pares)
        q = Fraction(m,1<<L)
        print("Resto",1+i,"mínimo",q,"desde",x,"partes por millón ≥",10**6*q.numerator//q.denominator)


if __name__=="__main__":
    p = ArgumentParser(description=__doc__)
    p.add_argument("--bases",nargs="+",required=True,type=Fraction)
    p.add_argument("--pasos",nargs="+",required=True,type=int)
    o = p.parse_args()
    for B in o.bases:
        assert B>=1
        for L in o.pasos:
            assert 0<=L<=256
            minimo(B,L)
