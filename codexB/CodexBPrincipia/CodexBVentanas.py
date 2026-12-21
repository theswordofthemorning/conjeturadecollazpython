"""Codex B. Comprobar el ejemplo, el margen uniforme y los tritos simultáneos."""
from argparse import ArgumentParser
from csv import DictReader, writer
from fractions import Fraction as F
from math import ceil, comb
from pathlib import Path

ERROR = F(1, 10**10)


def turno(j, b):
    h = j.bit_length()
    k = 20*(j+h+48+2*b)
    u = 12*j+13*h+608+26*b
    M = (1 << j)*3**u
    X = (k+4)*M
    assert 2**k < M and M*(k+1) <= X and 2**k*k < X
    assert X % ((1 << (j+2))*3**u) == 0
    assert ceil(F(2*X,2**k))*2**k <= 3*X
    perdida = F(216*(k-j+1)*3**b, 2**(h+48+2*b))
    assert perdida < ERROR
    return u, k, X


def comprobar(op):
    assert 3**6309 < 2**10000
    assert 2**500 * 27**10000 * 10**6309 < 20**10000 * 17**6309
    assert 27**20*2 < 40**20
    assert 3**12 > 2**19 and 3**13 > 2**20 and 3**608 > 2**960
    assert 216*105*10**10 < 2**48
    assert (100+40)*3 == 4*105 and (100+80)*3 < 4*(100+40)
    print('Inclinación binomial, precios y margen por columna verificados')
    m = 389
    u, k, X = turno(m, 0)
    print('m', m, 'h', m.bit_length(), 'u', u, 'k', k, 'factor', k+4, 'bits de X', X.bit_length())
    w = (6309*(k-1)+9999)//10000
    assert 2*3**(w-1) < 2**k
    peso = comb(k,w)
    n = peso
    for i in range(w+1,k+1):
        peso = peso*(k-i+1)//i
        n += peso
    assert n < 2**(k+1-k//20)
    print('Chequeo binomial directo en k', k, 'umbral inferior de peso', w)
    for b in [0,1,14,60,200]:
        for j in [16,17,24,25,389,390,511,512,1024]:
            turno(j,b)
    t,b = 2**375,14
    ub,kb,Xb = turno(m,b)
    print('b',b,'u',ub,'k',kb,'factor',kb+4,'bits de X',Xb.bit_length())
    filas = []
    with op.medidas.open() as f:
        for fila in DictReader(f):
            r,a,n,N,_,lo,hi = map(int,fila.values())
            assert N == 3**16 and r%9 == a and 0<n<N
            u0 = (r+1)//65536
            z = ((2**373*3-u0)*pow(9,-1,t))%t
            x = r+589824*z
            assert (x+1)%(2**391) == 3*2**389 and x%9 == a
            for _ in range(m):
                assert x%2 == 1
                x = (3*x+1)//2
            assert x%4 == 0
            piso = F(lo,10**12)-ERROR
            minimo = ceil(3**b*piso)
            print(r, 'ventana inferior x10^12',lo-100,'superior',hi,'columnas a 14',minimo)
            filas.append((r,z,lo-100,hi,minimo))
    with op.salida.open('w',newline='') as f:
        w = writer(f,lineterminator='\n')
        w.writerow('padre s375 piso12 techo12 al_menos_b14'.split())
        w.writerows(filas)


if __name__ == '__main__':
    p = ArgumentParser(description=__doc__)
    p.add_argument('--medidas', required=True, type=Path)
    p.add_argument('--salida', required=True, type=Path)
    if not __debug__:
        p.error('se necesitan comprobaciones')
    comprobar(p.parse_args())
