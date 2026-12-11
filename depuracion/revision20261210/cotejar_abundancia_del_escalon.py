"""Cuenta palabras que conservan el suelo y construye una pareja crítica por octava."""
import argparse
from math import comb

from cotejar_escalon_sesenta_y_cuatro import borde, tabla
from cotejar_semillas_de_interseccion import conserva_suelo, plazo
from cotejar_una_progresion_suficiente import paso


def peso_minimo(h):
    meta = 1 << h
    inferior, superior = 0, h
    while inferior < superior:
        medio = (inferior+superior)//2
        if 3**medio < meta:
            inferior = medio+1
        else:
            superior = medio
    return inferior


def contar_prefijos(n, s):
    anteriores = [1]+[0]*s
    for i in range(1, n+1):
        nuevas = [0]*(s+1)
        for k in range(peso_minimo(i), min(i, s)+1):
            nuevas[k] = anteriores[k]+(anteriores[k-1] if k else 0)
        anteriores = nuevas
    return anteriores[s]


def resto_binario(palabra):
    x, sitio, potencia = 0, 0, 1
    for j, bit in enumerate(palabra):
        if sitio % 2 != bit:
            x += 1 << j
            sitio += potencia
        sitio = paso(sitio)
        if bit:
            potencia *= 3
    return x


def construir(L, G, h, periodo, restos, dp_hasta, trits=None):
    ternario = 3**(G+1 if trits is None else trits)
    t = min(h, L-(ternario-1).bit_length())
    d = G+3
    n = t-d
    if n < 1:
        raise ValueError(f'La octava {L} y el reloj {G} no permiten la construcción indicada.')
    s = max(peso_minimo(h)-d, peso_minimo(n))
    if s > n:
        raise ValueError(f'Faltan bits libres en la octava {L} con G={G}.')
    palabras = (comb(n, s)*max(1, 3*s-2*n)+n-1)//n
    por_palabra = (1 << (L-t))//ternario
    garantizadas = palabras*por_palabra
    if n <= dp_hasta:
        exactas = contar_prefijos(n, s)
        assert exactas >= palabras
        print(f'Prefijos por recurrencia: {exactas.bit_length()} bits de cuenta.')
    # Los techos de i*s/n dan una palabra sobre la barrera en todos los pasos.
    pesos = [((i*s+n-1)//n) for i in range(n+1)]
    palabra = [1]*d+[y-x for x, y in zip(pesos, pesos[1:])]
    u = resto_binario(palabra)
    binario = 1 << t
    k = (737902-6385*u)*pow(6385*binario, -1, ternario) % ternario
    b = u+binario*k
    salto = binario*ternario
    b += (((1 << L)-b+salto-1)//salto)*salto
    a = 64*b+35
    assert b.bit_length() == L+1 and b % periodo in restos
    assert (6385*b-737902) % ternario == 0 and (b+1) % (1 << d) == 0
    assert 6385*b >= (6385+737902)*((1 << G)+1)
    sitio = b
    for bit in palabra:
        assert sitio % 2 == bit
        sitio = paso(sitio)
    assert h <= plazo(b) and conserva_suelo(b, b, h) and conserva_suelo(a, b, h)
    print(f'L={L}, G={G}, bits libres={n}, impares libres={s}, h={h}. '
          f'Al menos 2^{garantizadas.bit_length()-1} parejas distintas. Pareja física comprobada.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--octavas', nargs='+', type=int, required=True)
    ap.add_argument('--divisor', type=int, required=True, help='G=max(37,L//divisor).')
    ap.add_argument('--dp-hasta', type=int, required=True)
    args = ap.parse_args()
    if min(args.octavas) < 1 or args.divisor < 1 or args.dp_hasta < 0:
        ap.error('Se requieren octavas y divisor positivos y límite de recurrencia no negativo.')
    periodo, restos = borde(tabla())
    for L in args.octavas:
        h = max(37, L+L//8)
        casos = {(37, max(37, L//2)), (37, max(37, L)), (37, h), (max(37, L//args.divisor), h)}
        for G, reloj in sorted(casos):
            construir(L, G, reloj, periodo, restos, args.dp_hasta)
