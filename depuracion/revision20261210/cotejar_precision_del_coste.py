"""Reconstruye las ventanas óptimas con el primer trit omitido elegido en desacuerdo."""
import argparse
from fractions import Fraction

from cotejar_abundancia_del_escalon import construir, peso_minimo
from cotejar_escalon_sesenta_y_cuatro import borde, tabla
from cotejar_una_progresion_suficiente import paso
from cotejar_ventanas_sin_menores import cotejar_arbol


def comprobar(L, arbol_hasta, pasos):
    r, q = 737902, 6385
    m = max(2, peso_minimo(L-1))
    ternario, binario = 3**m, 1 << (L+3)
    periodo = binario*ternario
    assert (1 << L) <= 2*ternario
    if m > 2:
        assert 2*(ternario//3) < (1 << L)
    k = (r+q)*pow(q*binario, -1, ternario) % ternario
    x = binario*(k+ternario)-1
    if (q*x-r) % (3*ternario) == 0:
        x += periodo
    assert (q*x-r) % ternario == 0 and (q*x-r) % (3*ternario) != 0
    assert (x+1) % binario == 0 and q*x >= (r+q)*((1 << L)+1)
    assert x < 36*(4**L)
    for t in range(L+1):
        g = Fraction(1 << t, ternario)
        assert 0 < g <= 2 and g.denominator > 3
    if L <= arbol_hasta:
        cotejar_arbol(x, L)
    y = x
    for h in range(pasos+1):
        if y == 1:
            break
        if h < pasos:
            y = paso(y)
    llegada = str(h) if y == 1 else f'pendiente en {pasos}'
    print(f'L={L}, trits={m} en vez de {L+1}, x de {x.bit_length()} bits, '
          f'valoración exacta={m}, primera llegada al 1={llegada}.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--relojes', type=int, nargs='+', required=True)
    ap.add_argument('--arbol-hasta', type=int, required=True)
    ap.add_argument('--pasos', type=int, required=True)
    ap.add_argument('--octavas', type=int, nargs='*', default=[])
    args = ap.parse_args()
    if min(args.relojes) < 8 or min(args.arbol_hasta, args.pasos) < 0:
        ap.error('Se requieren relojes desde ocho y presupuestos no negativos.')
    for L in args.relojes:
        comprobar(L, args.arbol_hasta, args.pasos)
    if args.octavas:
        periodo, restos = borde(tabla())
        for L in args.octavas:
            G = max(37, L//16)
            construir(L, G, L+L//8, periodo, restos, 0, trits=peso_minimo(G-1))
    x, menor = 37478527, 27730559
    assert (6385*x-737902) % 6561 == 2187 and (x+1) % 64 == 0
    assert 6385*x >= (6385+737902)*(1+2**18)
    y = menor
    for _ in range(18):
        y = paso(y)
    assert menor < x and y == paso(x)
    print(f'Con sólo siete trits, {menor} alcanza el primer sitio de {x} en 18 pasos: {y}.')
