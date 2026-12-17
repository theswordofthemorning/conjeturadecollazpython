"""Comparar los dos primeros precios con la red de bajadas y los átomos de pendiente."""
import argparse
from array import array
from collections import Counter
from fractions import Fraction as Q

from control_cierre_techo import valor
from control_emparejar_fuente import parejas
from control_regreso_total import exigir
from control_techo_terminal import anadir, representante


def primero(n):
    d = 18*n+13
    if d % 4 == 3 and valor(d) % 4 == 3:
        return d
    if n % 3 != 0 and n % 9 != 8:
        return 16*n+11
    return None


def revisar(hasta, cotejo):
    padre = array('I', [0, 1])
    clases = Counter()
    for n, a, b in parejas(hasta):
        c = 24*n+17
        if n <= cotejo:
            for x in range(len(padre), c):
                padre.append(x)
                anadir(padre, x)
            exigir((a, b) == (representante(padre, 16*n+11), representante(padre, 18*n+13)),
                   (n, a, b))
        precio = primero(n)
        m = max(a, b)
        if precio:
            exigir(a != b and m == precio, (n, a, b, precio))
            if m == 18*n+13:
                exigir(3*c+1 == 4*m, (n, m))
                clases['derecha'] += 1
            else:
                exigir(2*c == 3*m+1, (n, m))
                clases['izquierda'] += 1
        else:
            exigir(a == b or 9*m <= 128*n+90, (n, a, b))
            clases['resto'] += 1
    print(hasta+1, 'activaciones, cotejo hasta', cotejo, dict(clases))
    for r in range(2, 14):
        modulo = 2**(r+1)
        entradas = [n for n in range(modulo) if (9*n+7) % 2**r == 2**(r-1)
                    and primero(n) == 18*n+13]
        exigir(len(entradas) == 1, (r, entradas))
    p = Q(1, 4)
    q = (1-p)*Q(5, 9)
    total = p*Q(2, 3)+q*Q(3, 4)
    exigir(total == Q(23, 48), total)
    print('activaciones', p, q, 'terminales', p*Q(2, 3), q*Q(3, 4), 'suma', total)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--cotejo', type=int, required=True)
    a = p.parse_args()
    exigir(0 <= a.cotejo <= a.hasta, vars(a))
    revisar(a.hasta, a.cotejo)


if __name__ == '__main__':
    main()
