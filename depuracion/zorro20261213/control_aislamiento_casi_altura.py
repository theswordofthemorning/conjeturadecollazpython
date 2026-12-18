"""Cierre de la ventana en todos los lectores y multiplicidades de los sitios altos."""
import argparse
from collections import Counter

from control_regreso_total import exigir, factor, paso
from control_ventana_exacta import limite
from reloj_terminales import recorrido


def probar(h, H, L):
    N = 2**(h+1)
    marcas, total, sitios = {}, Counter(), {}
    for A in [9*k+2 for k in range(N)]+[81*k+20 for k in range(N)]:
        z = A
        for _ in range(H):
            z = paso(z)
        k = limite(z)
        if k<=L or z<27*N:
            continue
        total['candidatos'] += 1
        a = z
        for i in range(k+1):
            if i+2<k:
                exigir(a%16!=11, (A,k,i))
            if i>L and a%36==26:
                marcas[a] = A
            if i>L and a%108==80:
                marcas[a] = A
            a = paso(a)
    for p in range(7*N//8, N):
        x = 81*p+20
        z, v = x, 0
        if x%8!=7:
            continue
        for i in range(H):
            v += z%2
            z = paso(z)
        if z%16!=11:
            continue
        total['orígenes'] += 1
        a, v = x, 0
        s = 54*p+13
        for i in range(H+3):
            if a%36==26 or a%108==80:
                f = (a+1) if a%36==26 else (a+1)//3
                r, u = factor(f,3)
                t = 2**r*u-1
                exigir(t in recorrido(x,H)[0], (p,t))
                if t>=s and (a+1)*2**i < (x+2)*3**v:
                    clave = (i,v,a)
                    exigir(sitios.setdefault(clave,p)==p, clave)
                    total['previas altas'] += 1
                    if a in marcas:
                        A = marcas[a]
                        exigir(t in recorrido(A,H)[0], (p,A,t))
                        total['visitas largas'] += 1
            v += a%2
            a = paso(a)
    print('franja', h, H, L, sorted(total.items()), 'sitios', len(sitios))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--alturas', type=int, nargs='+', required=True)
    parser.add_argument('--extras', type=int, nargs='+', required=True)
    args = parser.parse_args()
    for h in args.alturas:
        for L in args.extras:
            probar(h, h*2//3, L)
