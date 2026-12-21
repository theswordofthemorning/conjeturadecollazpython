"""Codex B. Primer contacto firmado con 17 por recorrido ascendente en el tiempo."""
from fractions import Fraction as F
from math import prod
import sys


def ratio(h):
    return F(2048,2187)*prod(F(3*m,3*m-1) for m in range(19+14*h,33+14*h,2))


def tope(Q):
    assert 17*ratio(0)<18
    assert ratio(1)<1 and ratio(6)<F(24,25)
    h=6
    c=18<<Q
    while c>=17:
        h+=1
        c*=F(24,25)
    return h


def salto(y):
    return (3*y-1)//2 if y%2 else y//2


def anclas(Q):
    H=tope(Q)
    print('Q',Q,'H exclusivo',H,file=sys.stderr)
    for i in range(1,17):
        a=i
        for _ in range(12):
            assert a!=17
            a=salto(a)
        assert a in (1,5,7,10)
    for b in range(17,18<<Q,2):
        a = b
        w = 0
        for d in range(11*H+Q):
            if a==17:
                q=d-11*(w//7)
                if w%7==0 and q<=Q:
                    assert q>=0 and b < (18<<q)
                    yield q,b,w//7
                break
            if a<17 or w>=7*H:break
            w+=a%2
            a=salto(a)


if __name__=='__main__':
    assert __debug__ and len(sys.argv)==2
    for r in sorted(anclas(int(sys.argv[1]))):
        print(*r)
