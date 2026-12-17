"""Resolver H(m)<2m en la activación 24n+17 siguiendo las dos direcciones."""
import argparse
from fractions import Fraction


def vivo(x, techo):
    if 2*x <= techo or x % 2 == 0:
        return False
    if x % 4 == 1 and 3*x+1 <= 2*techo:
        return False
    u = x+1
    r = (u & -u).bit_length()-1
    return ((u >> r)*(-1 if r % 2 else 1)) % 4 == 3


def recorrer(n, derecha):
    """Mínimo truncado, longitud visitada y exponentes de 2 y 3 en su pendiente m/c."""
    techo = 24*n+16
    x, dos, tres = (18*n+13, -2, 1) if derecha else (16*n+11, 1, -1)
    menor = x
    huella = dos, tres
    pasos = 0
    while True:
        pasos += 1
        if not vivo(x, techo):
            return 0, pasos, None
        if x < menor:
            menor = x
            huella = dos, tres
        if derecha:
            if x % 4 == 1:
                x = (3*x+1)//4
                dos -= 2
                tres += 1
            elif 3*x+1 <= 2*techo:
                x = (3*x+1)//2
                dos -= 1
                tres += 1
            else:
                break
        elif x % 3 == 2:
            x = (2*x-1)//3
            dos += 1
            tres -= 1
        elif x % 3 == 1 and 4*x-1 <= 3*techo:
            x = (4*x-1)//3
            dos += 2
            tres -= 1
        else:
            break
    return menor, pasos, huella


def razon(huella):
    dos, tres = huella
    return Fraction(2)**(-dos)*Fraction(3)**(-tres)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--indice', type=int, required=True)
    n = p.parse_args().indice
    if n < 0:
        p.error('El índice debe ser no negativo')
    a, j, u = recorrer(n, False)
    b, k, v = recorrer(n, True)
    print('mínimos truncados', a, b, 'visitas', j, k)
    if a == b:
        print('sin pérdida con H(m)<2m')
    else:
        m = max(a, b)
        c = 24*n+17
        print('m', m, 'H', c, 'H/m', Fraction(c, m), 'razón de pendientes', razon(u if a > b else v))


if __name__ == '__main__':
    main()
