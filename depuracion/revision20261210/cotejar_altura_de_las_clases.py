"""Reconstruye los mínimos de las clases mixtas por dos cálculos enteros."""
import argparse


def primero(r, q, B, M):
    dos, tres = 2**B, 3**M
    return dos*((r+q)*pow(q*dos, -1, tres) % tres)-1


def escalera(r, q, tope, muestras):
    x = primero(r, q, 11, 5)
    dos, tres = 2**11, 3**5
    meseta = mayor_meseta = 1
    mejor = (0, 8)
    cambios = 0
    for L in range(8, tope+1):
        if L > 8:
            nuevo_trit = tres < (1 << (L-1))
            factor = 6 if nuevo_trit else 2
            periodo = dos*tres
            for cifra in range(factor):
                y = x+cifra*periodo
                if (y+1) % (2*dos) == 0 and (not nuevo_trit or (q*y-r) % (3*tres) == 0):
                    break
            else:
                raise AssertionError('Falta un levantamiento.')
            cambios += int(y != x)
            meseta = meseta+1 if y == x else 1
            mayor_meseta = max(mayor_meseta, meseta)
            x = y
            dos *= 2
            if nuevo_trit:
                tres *= 3
        assert 0 < x < dos*tres and (1 << (L-1)) <= tres < 3*(1 << (L-1))
        assert (x+1) % dos == 0 and (q*x-r) % tres == 0
        salto = ((dos*tres)//x).bit_length()-1
        if salto > mejor[0]:
            mejor = salto, L
        if L in muestras or L == tope:
            # Se resuelve ahora en el orden contrario, empezando por el resto ternario.
            y = r*pow(q, -1, tres) % tres
            y += tres*((-1-y)*pow(tres, -1, dos) % dos)
            assert x == y
            print(f'{r}/{q}, L={L}: x de {x.bit_length()} bits, '
                  f'período de {(dos*tres).bit_length()} bits.')
    print(f'En 8..{tope}: {cambios} cambios, meseta más larga {mayor_meseta} niveles, '
          f'mayor suelo de log₂(P/x)={mejor[0]} por primera vez en L={mejor[1]}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--hasta', type=int, required=True)
    ap.add_argument('--muestras', nargs='+', type=int, required=True)
    args = ap.parse_args()
    if not all(8 <= n <= args.hasta for n in args.muestras):
        ap.error('Las muestras deben estar entre ocho y el tope.')
    for r, q in ((737902, 6385), (784445, 11513)):
        escalera(r, q, args.hasta, set(args.muestras))
