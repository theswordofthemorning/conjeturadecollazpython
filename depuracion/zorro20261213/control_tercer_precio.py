"""Separación entera de las tres primeras familias, contrastada con toda la red."""
import argparse
from array import array
from collections import Counter
from fractions import Fraction as Q

from control_dos_precios import primero
from control_emparejar_fuente import parejas
from control_regreso_total import exigir
from control_techo_terminal import anadir, representante


def tercera(n):
    if n % 9 == 8:
        k = (8*n-1)//9
        if k % 9 in (1, 2, 4, 5, 7) and primero(n) is None:
            return 16*k+11
    return None


def revisar(hasta, cotejo):
    padre = array('I', [0, 1])
    clases = Counter()
    extremo = None
    for n, a, b in parejas(hasta):
        c = 24*n+17
        if n <= cotejo:
            for x in range(len(padre), c):
                padre.append(x)
                anadir(padre, x)
            exigir((a, b) == (representante(padre, 16*n+11), representante(padre, 18*n+13)),
                   (n, a, b))
        m = max(a, b)
        t = tercera(n)
        if t is not None:
            exigir(a == t and b < a and 16*c == 27*t+23, (n, a, b))
            clases['tercera'] += 1
        y = primero(n) or t
        if y:
            exigir(a != b and m == y and 10*c < 17*m, (n, a, b, y))
        elif a != b:
            exigir(4*m <= 54*n+40 and 23*m <= 13*c, (n, m))
            v = (Q(c, m), n, m)
            extremo = min(v, extremo) if extremo else v
            clases['resto'] += 1
        else:
            clases['cierres'] += 1
    exigir(extremo == (Q(23, 13), 6, 91), extremo)
    print(hasta+1, 'activaciones, cotejo hasta', cotejo, dict(clases))
    print('primer valor fuera de las tres familias', extremo)
    residuos = [n for n in range(81) if n % 9 == 8 and (8*n-1)//9 % 9 in (1, 2, 4, 5, 7)]
    p = Q(3, 4)*Q(len(residuos), 81)
    q = p*Q(27, 32)
    exigir((p, q, Q(23, 48)+q) == (Q(5, 108), Q(5, 128), Q(199, 384)), (p, q))
    print('residuos módulo 81', residuos, 'masa de la tercera', p, q, 'acumulada', Q(23, 48)+q)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--cotejo', type=int, required=True)
    a = p.parse_args()
    exigir(8 <= a.cotejo <= a.hasta, vars(a))
    revisar(a.hasta, a.cotejo)


if __name__ == '__main__':
    main()
