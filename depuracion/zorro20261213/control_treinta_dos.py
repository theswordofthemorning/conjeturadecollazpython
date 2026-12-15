"""Familia del visitante una unidad por debajo a 32 pasos. Controles por órbitas."""
from argparse import ArgumentParser
from fractions import Fraction

from control_cortes import corte, menor, pruebas
from control_meseta import iterar, valoracion
from control_pares_separados import padres, palabra_de
from verificar_bloques import clasificar


def medir(largo):
    a,b = 2854174111,2408209407
    A,B = 2**32,27*2**27
    assert 0 < b < a < A and B < A
    assert corte(a,32) == (20853944120,22)
    assert corte(b,27) == (20853944119,19)
    assert palabra_de(a,16) == 'IPIIPIIPIIPIIIPI'
    r = a%2**19
    assert not any(pruebas(r,19,*corte(r,19),lambda y,p: menor(y,p,19)))
    restos = {r for r,_,_ in padres()}
    casos = [i for i in range(9) if (a+A*i)%589824 in restos]
    assert casos == [0,2,3,5,8]
    print('Índices y padres',[(i,(a+A*i)%589824) for i in casos])
    for t in range(64):
        n,m = a+A*t,b+B*t
        x = iterar(n,16)[0]
        assert valoracion(x+1) == 1
        u = (x-1)//2
        assert iterar(u,21)[0] != iterar(3*u+2,21)[0]
        assert iterar(n,32)[0] == iterar(m,27)[0]+1
    print('Residuos del nivel uno incompatibles',64)
    for s in range(1,largo+1):
        for i in casos:
            t = i
            for j in range(s+2):
                n = a+A*t
                if iterar(n,32+j)[0]%2 != int(j < s):
                    t += 9 << j
            n,m = a+A*t,b+B*t
            q,res = divmod(iterar(n,32)[0]+1,1 << s)
            assert not res and 3**s*q%4 == 1
            assert n%589824 == (a+A*i)%589824
            y,u = iterar(n,34+s)
            z,v = iterar(m,29+s)
            assert y == z and v+3 == u
            assert 0 < m < n
            # La persistencia de F permite buscar sólo en el último corte previo.
            Y,w = iterar(n,33+s)
            assert clasificar(n,33+s,Y,w+2) == 0
            if s == 1 and i == 5:
                print('Ejemplo, índice, origen, menor, sitio',t,n,m,y)
    print('Longitudes probadas y progresiones',largo,largo*len(casos))
    r6,m6 = 33226544239,29534705991
    assert r6%589824 == 578671 and 578671 in restos
    assert palabra_de(r6,16) == palabra_de(a,16)
    r = r6%2**19
    assert not any(pruebas(r,19,*corte(r,19),lambda y,p: menor(y,p,19)))
    for t in range(64):
        n,m = r6+(9 << 32)*t,m6+(1 << 35)*t
        x = iterar(n,16)[0]
        assert valoracion(x+1) == 1
        u = (x-1)//2
        assert iterar(u,21)[0] != iterar(3*u+2,21)[0]
        assert iterar(n,32)[0] == iterar(m,35)[0]+1
    for s in range(1,largo+1):
        t = 0
        for j in range(s+2):
            n = r6+(9 << 32)*t
            if iterar(n,32+j)[0]%2 != int(j < s):
                t += 1 << j
        n,m = r6+(9 << 32)*t,m6+(1 << 35)*t
        y,u = iterar(n,34+s)
        z,v = iterar(m,37+s)
        assert y == z and v == u+2 and 0 < m < n
        Y,w = iterar(n,33+s)
        assert clasificar(n,33+s,Y,w+2) == 0
        if s == 1:
            print('Sexto padre, índice, origen, menor, sitio',t,n,m,y)
    previo = Fraction(509636809011,1825361100800)
    masa = Fraction(1+len(casos),6800*2**16*4)
    print('Ganancia y unión sobre pendientes',masa,previo+masa)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--largo',type=int,required=True)
    medir(parser.parse_args().largo)
