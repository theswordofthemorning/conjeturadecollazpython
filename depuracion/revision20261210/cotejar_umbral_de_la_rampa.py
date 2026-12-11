"""Compara cada pendiente con el tamaño físico en la rampa de impares."""
import argparse
from fractions import Fraction
from itertools import product

from cotejar_reloj_del_primer_trit_libre import fechas
from cotejar_ventanas_sin_menores import cotejar_arbol


def separaciones():
    encima = []
    debajo = []
    for u in range(1, 128):
        tres = 3**u
        bajo = 1 << (tres.bit_length()-1)
        encima.append((Fraction((2*bajo-tres) << u, tres), u))
        debajo.append((Fraction((tres-bajo) << u, tres), u))
    assert min(encima) == (Fraction(2, 3), 1)
    assert min(debajo) == (Fraction(4, 9), 2)
    assert 2**128 >= 2*258**14 and 130**14 < 2*129**14
    for K in (1, 2, 64):
        for v in range(1, 13):
            for e in range(8):
                R = 2**e*Fraction(3, 2)**v
                if R > K:
                    assert 4*(R-K) >= 1
                if R < K:
                    assert 32*(K-R) >= K
    print('Separación escalada en 1≤u≤127: 2/3 por arriba, 4/9 por abajo. '
          'Base y razón para enlazar con Rhin en u≥128 verificadas.')


def palabras_cortas(tope):
    cantidad = 0
    for h in range(tope+1):
        for palabra in product('EO', repeat=h):
            s = palabra.count('O')
            for j in range(tope+1):
                H = max(2, j, h-1)
                x = (1 << (H+3))-1
                y = Fraction(3, 2)**j*(x+1)-1
                R = Fraction(3, 2)**j
                for letra in reversed(palabra):
                    if letra == 'O':
                        y = (2*y-1)/3
                        R *= Fraction(2, 3)
                    else:
                        y *= 2
                        R *= 2
                assert R*(x+1)-2**(h-s) <= y < R*(x+1)
                for K in (1, 2, 64):
                    if R > K:
                        assert y >= K*x+K
                    if R < K:
                        assert y < K*x
                cantidad += 1
    print(f'{cantidad} combinaciones de sitio y palabra hasta {tope} pasos, '
          'incluidas palabras de origen racional.')


def primeras_clases(L):
    for r, q in ((737902, 6385), (784445, 11513)):
        M = 2
        while True:
            plazos = fechas(r, q, M, L)
            if min(plazos[K].h for K in (2, 64)) > L:
                break
            M += 1
        binario = 1 << (L+3)
        tres = 3**M
        x = binario*((r+q)*pow(q*binario, -1, tres) % tres)-1
        assert 0 < x < binario*tres and (q*x-r) % tres == 0
        cotejar_arbol(x, L)
        print(f'{r}/{q}, H=D={L}, M={M}, menor positivo x={x}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--palabras', type=int, required=True)
    ap.add_argument('--relojes', type=int, nargs='+', required=True)
    args = ap.parse_args()
    if args.palabras < 0 or min(args.relojes) < 8:
        ap.error('Se requiere tope no negativo y relojes de al menos ocho.')
    separaciones()
    palabras_cortas(args.palabras)
    for reloj in args.relojes:
        primeras_clases(reloj)
