"""Resolver activaciones mediante dos árboles acotados y un solo tramo directo."""
import argparse
from collections import Counter

from control_corte_inverso import minimo
from control_emparejar_fuente import parejas
from control_regreso_total import exigir, paso
from red_finita import indice_exterior


def resolver(n, t, h):
    M = 24*n+16
    a = minimo(M, n, h)
    exigir(a <= M, (n, a))
    if not a:
        return 'origen', None
    y = 18*n+13
    for j in range(t+1):
        if y < a:
            return 'caida', a
        if j == t:
            break
        k = indice_exterior(M, y)
        if k is not None:
            b = minimo(M, k, h)
            exigir(b <= M, (n, k, b))
            if not b:
                return 'destino', None
            if a == b:
                return 'cierre', 0
            return ('circuito' if a > b else 'union'), max(a, b)
        y = paso(y)
    return 'espera', None


def revisar(hasta, plazos, factor):
    print('índices t h caida circuito union cierre origen destino espera aciertos')
    columnas = 'caida circuito union cierre origen destino espera'.split()
    tablas = [Counter() for _ in plazos]
    for n, a, b in parejas(hasta):
        esperado = 0 if a == b else max(a, b)
        decidido = False
        for t, tabla in zip(plazos, tablas):
            caso, valor = resolver(n, t, factor*t)
            tabla[caso] += 1
            if valor is not None:
                exigir(valor == esperado, (n, t, a, b, caso, valor))
                exigir((caso in ('circuito', 'caida')) == (a > b), (n, t, caso, a, b))
                decidido = True
            else:
                exigir(not decidido, (n, t, caso))
    for t, tabla in zip(plazos, tablas):
        print(hasta+1, t, t*factor, *(tabla[k] for k in columnas),
              sum(tabla[k] for k in columnas[:4]))


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--plazos', type=int, nargs='+', required=True)
    p.add_argument('--factor', type=int, required=True)
    a = p.parse_args()
    exigir(min(a.hasta, a.factor, *a.plazos) >= 0, vars(a))
    revisar(a.hasta, sorted(set(a.plazos)), a.factor)


if __name__ == '__main__':
    main()
