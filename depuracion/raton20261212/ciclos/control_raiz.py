"""Pruebas enteras de ventanas abiertas y de las dos escalas de Camaleonas."""
from argparse import ArgumentParser
from fractions import Fraction
from math import isqrt, prod

from control_giros import plazo


def comprobar_ventanas(origenes, ancho, pasos):
    tramos = prefijos = impares = vuelta = 0
    for x in range(1, origenes+1):
        valores = [x]
        for _ in range(ancho+pasos):
            z = valores[-1]
            valores.append(z//2 if z%2 == 0 else (3*z+1)//2)
        for h in range(1, ancho+1):
            producto = prod(z+1 for z in valores[:h])
            # Cota inferior para la altura inicial, sin logaritmos en coma flotante.
            altura = (h+1)*h+producto.bit_length()-1
            inicio = s = 0
            for n in range(1, pasos+1):
                # Se detiene el control al reunirse las fases.
                if valores[n] == valores[n+h]:
                    vuelta += 1
                    break
                cambio = (valores[n-1]^valores[n+h-1]) & 1
                s += cambio
                prefijos += 1
                impares += s%2
                assert n*h*(2*h+1)**(s//2)*2**s <= 7*altura*3**s*(2*h)**(s//2)
                if not cambio and n < pasos:
                    continue
                fin = prod(z+1 for z in valores[n:n+h])
                peso = sum(z%2 for z in valores[inicio:inicio+h])
                largo = n-inicio
                assert 1 << (h*largo) <= producto << (h*(1+h))
                assert fin << ((2*h-peso)*largo) <= producto*3**(h*largo)
                producto = fin
                inicio = n
                tramos += 1
    print('Prefijos sin reunión |', prefijos, '| saldo impar |', impares,
          '| tramos |', tramos, '| comparaciones detenidas por reunión |', vuelta)


def comprobar_escalas(maximo):
    assert maximo >= 102
    assert Fraction(325, 303)**7 > Fraction(8, 5)
    assert 2**14*100**1024 <= 101**1024
    assert 196*4097**4*100**4096 <= 101**4096
    assert Fraction(1001, 1000)**4 <= Fraction(101, 100)
    assert 49*2*4097**2 < 100*4096**2
    for s in range(82, maximo+1):
        t = isqrt(s//2)
        assert 2*t*t <= s < 2*(t+1)**2
        assert 15*s+(s+2)//2*((65*(s//2)+40)//41) <= s*s
        assert (s*plazo(16*s, s//2)+s*s)*3**s <= 49*s*s*4**s
        for h in (1, 6*t-1, 6*t, 6*t+1, s*s):
            if h < 6*t:
                assert 12*(2*h+1)**t >= 13*(2*h)**t
            else:
                assert 6*(2*h//3+t) <= 5*h
    for s in (33554431, 33554432, 33554433, 2*4097**2-1, 2*4097**2):
        t = isqrt(s//2)
        assert 2*t*t <= s < 2*(t+1)**2
        assert (t >= 4096) == (s >= 33554432)
        assert 49*s*s*100**t <= 101**t
        print(f'S={s} | t={t} | 49 S² ≤ (101/100)^t')
    print(f'Presupuestos 82..{maximo} | ambos lados de d=6t y plazo lejano comprobados')


if __name__ == '__main__':
    argumentos = ArgumentParser(description=__doc__)
    for nombre in ('origenes', 'ancho', 'pasos', 'maximo'):
        argumentos.add_argument('--'+nombre, type=int, required=True)
    opciones = argumentos.parse_args()
    comprobar_ventanas(opciones.origenes, opciones.ancho, opciones.pasos)
    comprobar_escalas(opciones.maximo)
