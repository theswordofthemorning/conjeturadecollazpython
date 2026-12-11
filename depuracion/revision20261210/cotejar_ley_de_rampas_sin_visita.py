"""Comprueba la cuenta por clases de palabras ganadoras y orígenes marcados."""
import argparse
from fractions import Fraction
from math import gcd

from cotejar_prefijos_del_maximo import resolver


def tabla(s):
    modulo = 3 ** s
    filas = []
    for c in range(modulo):
        g, empates = resolver(c, s, Fraction(1))
        h, r, aditivo = max(empates, key=lambda palabra: palabra[2])
        y = c or modulo
        n, resto = divmod((y << h) - aditivo, 3 ** r)
        assert resto == 0 and n >= 1
        salidas = []
        z = n
        for _ in range(h):
            salidas.append(z % 2)
            z = (3 * z + 1) // 2 if z % 2 else z // 2
        assert z == y and sum(salidas) == r
        rampa = next((i for i, bit in enumerate(salidas) if not bit), h)
        filas.append((g, h, r, aditivo, rampa))
    return filas


def cuenta_por_clases(filas, x, k, trits, resto):
    periodo = 2 * len(filas)
    modulo = 3 ** trits
    total, masa = 0, Fraction(0)
    for c, (g, h, r, aditivo, rampa) in enumerate(filas):
        if g >= 2 or rampa < k:
            continue
        y = c or periodo
        if y % 2:
            y += len(filas)
        n = ((y << h) - aditivo) // 3 ** r
        salto = (periodo << h) // 3 ** r
        divisor = gcd(salto, modulo)
        if (resto - n) % divisor:
            continue
        ciclo = modulo // divisor
        indice = ((resto - n) // divisor * pow(salto // divisor, -1, ciclo)) % ciclo
        primero = y + indice * periodo
        ancho = periodo * ciclo
        limite = x * g.numerator // g.denominator
        total += max(0, 1 + (limite - primero) // ancho)
        masa += g / ancho
    return total, masa


def cuenta_directa(filas, x, k, trits, resto):
    cuenta = 0
    for y in range(2, 2 * x + 1, 2):
        g, h, r, aditivo, rampa = filas[y % len(filas)]
        if g < 2 and rampa >= k and y <= x * g:
            n = ((y << h) - aditivo) // 3 ** r
            cuenta += n % 3 ** trits == resto
    return cuenta


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--grado', type=int, required=True)
    ap.add_argument('--hasta', type=int, required=True)
    ap.add_argument('--trits', type=int, nargs='+', required=True)
    args = ap.parse_args()
    if args.grado < 0 or args.hasta < 2 or min(args.trits) < 0:
        ap.error('Se necesita grado y trits no negativos y hasta≥2.')
    anterior = []
    cambios = 0
    for s in range(args.grado + 1):
        filas = tabla(s)
        nuevos = 0
        if anterior:
            for c, ficha in enumerate(filas):
                vieja = anterior[c % len(anterior)]
                if ficha != vieja:
                    assert ficha[0] > vieja[0]
                    nuevos += 1
        cambios += nuevos
        anterior = filas
        for trits in args.trits:
            for resto in sorted({0, 1 % 3**trits, 3**trits - 1}):
                for k in (0, 1, 3):
                    total, masa = cuenta_por_clases(filas, args.hasta, k, trits, resto)
                    assert abs(total - args.hasta * masa) <= 1 + 2 * cambios
                    if s == args.grado:
                        assert total == cuenta_directa(filas, args.hasta, k, trits, resto)
        total, masa = cuenta_por_clases(filas, args.hasta, 0, 0, 0)
        print(f's={s}, clases que cambian={nuevos}, masa sin marca={masa}, '
              f'cuenta finita={total}, error respecto de X·masa={total-args.hasta*masa}.')
    total, masa = cuenta_por_clases(filas, args.hasta, 3, 1, 0)
    print(f'Rampa de al menos tres y origen múltiplo de tres: masa truncada={masa}, cuenta={total}.')
