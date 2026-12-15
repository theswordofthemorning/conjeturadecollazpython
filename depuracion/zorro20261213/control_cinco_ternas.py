"""Contraste de los dos visitantes y el primer corte de F en las cinco familias."""
from argparse import ArgumentParser
from collections import Counter

from control_meseta import iterar, limite, valoracion
from control_rama_impar import inversas
from verificar_bloques import clasificar


def probar(tope):
    cuenta = Counter()
    for i in range(9):
        n = 48127+(i << 19)
        y, w = iterar(n,19)
        assert w == 13
        if i in {0,2,5,8}:
            assert clasificar(n,19,y,w+2) == 2
            continue
        k = limite(19-w)
        r = -(y+1)*pow(3**(w+2),-1,1 << k)%(1 << k)
        N = n+(9 << 19)*r
        Y, W = iterar(N,19+k)
        assert W == w+k and list(inversas(Y,W+2,19+k)) == [(N,19+k,9 << (19+k))]
        print('Índice, padre, base, K, r, N, Y',i,n%589824,n,k,r,N,Y)
        for t in range(tope):
            d = i+9*t
            x = 48127+(d << 19)
            y, w = iterar(x,19)
            a = valoracion(y+1)
            z = ((y+1) >> a)//3
            b = 43363+472392*d
            c = 36095+393216*d
            assert y+1 == (3*z << a) and z%2
            assert 0 < b < x and iterar(b,3) == ((y-2)//3,2)
            assert 0 < c < x and iterar(c,17) == (3*y+2,13)
            izq = 3**a*z%4 == 3
            m,j = (b,3) if izq else (c,17)
            assert iterar(m,j+a+2)[0] == iterar(x,19+a+2)[0]
            for h in (19+a+1,19+a+2):
                u,p = iterar(x,h)
                assert (clasificar(x,h,u,p+2) == 2) == (h == 21+a)
            cuenta['izquierdo' if izq else 'derecho'] += 1
    print('Miembros por clase y visitas efectivas',tope,dict(cuenta))


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--tope', type=int, required=True)
    probar(parser.parse_args().tope)
