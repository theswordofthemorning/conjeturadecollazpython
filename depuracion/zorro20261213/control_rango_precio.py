"""Comparar la selección y el conteo por congruencias con la red incremental P,D,R,V."""
import argparse
from array import array
from fractions import Fraction as Q

from control_regreso_total import exigir
from control_techo_terminal import anadir, representante
from rango_precio import familias, indices, seleccion, sin_cierres, terminales


def revisar(hasta, triangulo):
    madre = array('I', [0, 1])
    nacidos = [0, 0]
    precios = []
    clases = [0, 0, 0]
    cierres = pruebas = 0
    for m in range(2, (16*hasta+8)//9+1):
        if m % 24 == 17:
            n = m//24
            a = representante(madre, 16*n+11)
            b = representante(madre, 18*n+13)
            if a == b:
                cierres += 1
            else:
                x = max(a, b)
                if 13*m < 23*x:
                    i = 0 if 3*m < 4*x else 1 if 16*m < 27*x else 2
                    clases[i] += 1
                    if x <= hasta:
                        precios.append((Q(m, x), x))
            exigir(tuple(clases) == tuple(indices(i, n) for i in range(3)), (n, clases))
        madre.append(m)
        _, origen = anadir(madre, m)
        nacidos.append(nacidos[-1]+(origen is not None))
        exigir(nacidos[m] == terminales(m), (m, nacidos[m]))
        if m <= (16*triangulo+8)//9:
            suma = 0
            for x in range(1, min(triangulo, m)+1):
                suma += x > 1 and madre[x] == x
                if 9*m <= 16*x+8:
                    exigir(sin_cierres(x, m)+cierres == suma, (x, m, suma, cierres))
                    pruebas += 1
    exigir(sin_cierres(1, 1) == 0, 1)
    exigir(sum(familias(hasta)) == len(precios), hasta)
    for j, (q, x) in enumerate(sorted(precios), 1):
        exigir(seleccion(hasta, j) == (x, q), (j, q, x))
    if len(precios) < terminales(hasta):
        exigir(seleccion(hasta, len(precios)+1) is None, hasta)
    print('X', hasta, 'terminales', nacidos[hasta], 'puestos', len(precios), 'cierres', cierres)
    print('pares X,M en el triángulo hasta X', triangulo, pruebas+1)


def grandes(exponentes):
    for e in exponentes:
        x = 10**e
        u = terminales(x)
        j = (u+1)//2
        m, q = seleccion(x, j)
        exigir(q == Q(27*m+23, 16*m), (x, m, q))
        a, b, c = familias(x)
        exigir(a+b+c-familias(m-1)[2] == j, (x, j))
        error = x*(q-Q(27, 16))-Q(345, 112)
        print('10^', e, 'puesto', j, 'm', m, 'error escalado', error)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--triangulo', type=int, required=True)
    p.add_argument('--exponentes', nargs='+', type=int, required=True)
    a = p.parse_args()
    exigir(1 <= a.triangulo <= a.hasta and min(a.exponentes) >= 4, vars(a))
    revisar(a.hasta, a.triangulo)
    grandes(a.exponentes)


if __name__ == '__main__':
    main()
