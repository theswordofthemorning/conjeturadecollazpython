"""Compara orígenes físicos y ganancias, hasta la profundidad declarada."""
import argparse
from fractions import Fraction


def cotejar(inicio, ancho, h, umbrales):
    fin = inicio+ancho
    directos = [set() for _ in range(ancho)]
    for u in range(1,fin):
        y, s = u, 0
        for j in range(h+1):
            if inicio <= y < fin:
                directos[y-inicio].add((u,j,s))
            s += y%2
            y = (3*y+1)//2 if y%2 else y//2
    for y in range(inicio,fin):
        inversos = set()
        pila = [(y,0,0)]
        while pila:
            u,j,s = pila.pop()
            if u<fin:
                inversos.add((u,j,s))
            if j<h:
                pila.append((2*u,j+1,s))
                if u%3==2:
                    pila.append(((2*u-1)//3,j+1,s+1))
        assert directos[y-inicio] == inversos
        assert len({u for u,_,_ in inversos}) == len(inversos)
        razones = [(Fraction(3**s,2**j),Fraction(y,u),j) for u,j,s in inversos]
        mejor = max(g for g,_,_ in razones)
        tiempos = {j for g,_,j in razones if g==mejor}
        reloj, = tiempos
        assert max(razones,key=lambda fila:fila[1])[2] == reloj
        epsilon = Fraction(3,2)**h/inicio
        for k in umbrales:
            homogeneas = sum(g>k for g,_,_ in razones)
            fisicas = sum(c>k for _,c,_ in razones)
            cerca = sum(k*(1-epsilon)<g<=k for g,_,_ in razones)
            assert homogeneas <= fisicas <= homogeneas+cerca
    print(f'Intervalo [{inicio},{fin}), h={h}: {sum(map(len,directos))} llegadas físicas cotejadas; '
          f'mismo reloj del mínimo en los {ancho} blancos.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--inicio', type=int, required=True)
    ap.add_argument('--ancho', type=int, required=True)
    ap.add_argument('--plazo', type=int, required=True)
    ap.add_argument('--umbrales', type=Fraction, nargs='+', required=True)
    args = ap.parse_args()
    if args.plazo<0 or args.ancho<=0 or min(args.umbrales)<1 or args.inicio<=2*Fraction(9,2)**args.plazo:
        ap.error('Use inicio>2(9/2)^plazo, ancho positivo y umbrales de al menos uno.')
    assert Fraction(981,1000)**110 < Fraction(1,8)
    assert Fraction(49,50)**110 < Fraction(1,8)
    # (1+√3)² < 8(49/50)² equivale a √3 < 4(49/50)²−2.
    margen = 4*Fraction(49,50)**2-2
    assert margen>0 and margen**2>3
    cotejar(args.inicio,args.ancho,args.plazo,args.umbrales)
