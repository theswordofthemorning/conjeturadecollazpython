"""Comprueba las anclas de Weaver y los signos de los tres vecinos intermedios."""
import argparse
from fractions import Fraction

COLAS = ('1101101101011011011010110110101101', '1111111111011100011111001100001100')
ANCLAS = [
    (3967519,'11011011101011101010','11111111010101110000',15,12046,86196691891645),
    (4114975,'11011011101011011010','11111111010101010100',20,263800,68121201556861),
]
DENOMINADOR = 3**13-2**20


def afines(palabra):
    s = b = 0
    for j, bit in enumerate(map(int,palabra)):
        b = 3**bit*b+bit*2**j
        s += bit
    return 3**s,b,2**len(palabra)


def residuo(palabra):
    a,b,d = afines(palabra)
    return -b*pow(a,-1,d)%d


def aplicar(palabra, x):
    a,b,d = afines(palabra)
    return (a*x+b)/d


def pasos_fisicos(x, j):
    bits = []
    for _ in range(j):
        bit = x%2
        bits.append(str(bit))
        x = (3**bit*x+bit)//2
    return ''.join(bits)


def verificar(k, n):
    for b, inferior, superior, entrada, positivo, sin_bucle in ANCLAS:
        p = Fraction(-b,DENOMINADOR)
        assert aplicar(inferior,p)==p and aplicar(superior,p+4)==p+4
        w1,w2 = inferior*k+COLAS[0], superior*k+COLAS[1]
        j,r = len(w2),w2.count('1')
        m = residuo(w2)+2**j
        assert pasos_fisicos(m,j)==w2 and pasos_fisicos(m-4,j)==w1
        t = ((m+1)&-(m+1)).bit_length()-1
        u = (m+1)//2**t
        assert (t,3**(t-2)*u%8) == ((8,3) if k else (10,7))
        comun = aplicar(w2,p+4)
        assert comun == aplicar(w1,p) < -1
        d = (3**(r+n)).bit_length()
        cierre = '1'*n+'0'*(d-j-n)
        assert 2**(d-1)<3**(r+n)<2**d
        for i in (1,2,3):
            bits = pasos_fisicos(m-i,j)
            if k:
                assert aplicar(bits[:entrada],p+4-i) == Fraction(positivo,DENOMINADOR)
            else:
                assert aplicar(bits,p+4-i) == Fraction(sin_bucle,36624461201408)
            assert aplicar(bits,p+4-i)>0
        assert aplicar(cierre,comun)<0
        print(f'B={b}, k={k}, t={t}, J={j}, n={n}: D={d}, {d-j-n} mitades finales, signos verificados.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--vueltas', type=int, nargs='+', required=True)
    ap.add_argument('--impares', type=int, nargs='+', required=True)
    args = ap.parse_args()
    if min(args.vueltas+args.impares)<0:
        ap.error('Use números de vueltas y de salidas impares no negativos.')
    for k in args.vueltas:
        for n in args.impares:
            verificar(k,n)
