"""Comprueba la identidad firmada de pesos y la contribución de cada patrón finito."""
import argparse
from bisect import bisect_left
from fractions import Fraction


def peso(y, h):
    s = 0
    for _ in range(h):
        b = y%2
        s += b
        y = (3*y+1)//2 if b else y//2
    return s


def cotejar_pares(r, h):
    subida = bajada = 0
    for x in range(2**h,2**(h+1)):
        diff = r+peso(3**r*(x+1)-1,h)-peso(x,h)
        subida += max(diff,0)
        bajada += max(-diff,0)
    assert subida-bajada == r*2**h
    assert 2*bajada < 31*2**h
    print(f"r={r}, h={h}: media de la diferencia negativa={Fraction(bajada,2**h)}.")


def cotejar_patrones(ancho):
    total = 0
    for mascara in range(1,2**ancho,2):
        fronteras = [j for j in range(ancho) if mascara & (1 << j)]
        for izquierda in (0,1):
            derecha = (izquierda+len(fronteras))%2
            def color(j):
                return (izquierda+bisect_left(fronteras,j))%2
            for r in (1,2,ancho,2*ancho):
                hacia_arriba = hacia_abajo = 0
                for i in range(-r,ancho+1):
                    a,b = color(i),color(i+r)
                    hacia_arriba += a < b
                    hacia_abajo += a > b
                assert hacia_arriba-hacia_abajo == r*(derecha-izquierda)
                assert hacia_arriba+hacia_abajo <= r*len(fronteras)
                if r >= ancho and izquierda != derecha:
                    assert hacia_arriba+hacia_abajo == r
            total += 1
    print(f"{total} patrones orientados con primera frontera cero, soporte en [0,{ancho-1}].")


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--separaciones',type=int,nargs='+',required=True)
    p.add_argument('--horizonte',type=int,required=True)
    p.add_argument('--ancho',type=int,required=True)
    args = p.parse_args()
    if min(args.separaciones)<1 or args.horizonte<0 or args.ancho<1:
        p.error('Las separaciones y el ancho deben ser positivos y el horizonte no negativo.')
    cotejar_patrones(args.ancho)
    for r in args.separaciones:
        cotejar_pares(r,args.horizonte)
    inferior = Fraction(2**20,2**20+11580584)
    superior = Fraction(2**20,2**20+3170953)
    print(f"Probabilidad entre {inferior} y {superior}; en puntos por diez mil, "
          f"[{int(10000*inferior)},{-(-10000*superior).__floor__()}].")
