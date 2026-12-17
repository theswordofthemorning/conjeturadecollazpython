"""Dos recorridos orientados frente a las uniones incrementales y la red completa."""
import argparse
from array import array
from collections import Counter

from control_emparejar_fuente import parejas
from control_razon_precio import razon as pendiente_por_marca
from control_regreso_total import exigir
from control_techo_terminal import anadir, representante
from precio_mitad import recorrer, razon


def revisar(hasta, cotejo, plazo):
    madre = array('I', [0, 1])
    clases = Counter()
    duracion = Counter()
    maximo = 0
    for n, a, b in parejas(hasta):
        techo = 24*n+16
        if n <= cotejo:
            for x in range(len(madre), techo+1):
                madre.append(x)
                anadir(madre, x)
            exigir((a, b) == (representante(madre, 16*n+11), representante(madre, 18*n+13)),
                   (n, a, b))
        u, j, s = recorrer(n, False)
        v, k, t = recorrer(n, True)
        exigir(u == (a if 2*a > techo else 0), (n, a, u))
        exigir(v == (b if 2*b > techo else 0), (n, b, v))
        exigir((u != v) == (a != b and techo+1 < 2*max(a, b)), (n, a, b, u, v))
        duracion[j+k] += 1
        maximo = max(maximo, j+k)
        if u != v:
            par = s if u > v else t
            clases[par] += 1
            if n <= cotejo:
                exigir(razon(par) == pendiente_por_marca(n, a, b, plazo), (n, a, b, par))
    print(hasta+1, 'activaciones, cotejo hasta', cotejo, 'plazo de marcas', plazo)
    print('visitas', sum(i*c for i, c in duracion.items()), 'máximo conjunto', maximo)
    print('pérdidas con H(m)<2m', sum(clases.values()))
    for par in sorted(clases, key=razon):
        print(razon(par), clases[par])


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--hasta', type=int, required=True)
    p.add_argument('--cotejo', type=int, required=True)
    p.add_argument('--plazo', type=int, required=True)
    a = p.parse_args()
    exigir(0 <= a.cotejo <= a.hasta and a.plazo > 0, vars(a))
    revisar(a.hasta, a.cotejo, a.plazo)


if __name__ == '__main__':
    main()
