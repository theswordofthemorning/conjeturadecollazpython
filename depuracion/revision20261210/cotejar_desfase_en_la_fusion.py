"""Certifica cuán próximas pueden quedar dos ganancias en una primera fusión alta."""
import argparse
from fractions import Fraction
from math import comb
from decimal import Decimal, localcontext


def cota_correccion(k):
    centro = 256
    tasa = Fraction(966325, 1000000)
    cuadrado = 8 * tasa**2 - (4 + Fraction(1, centro))
    assert cuadrado > 0 and cuadrado**2 > 4 * (3 + Fraction(1, centro))
    suelo = 3 << k
    assert suelo > 2 * centro
    borde = Fraction(centro, suelo // 2 - centro)
    factor = Fraction(centro + 1, 3) * Fraction(suelo, suelo - centro)
    return borde + factor * (Fraction(2 * (k + 1), suelo)
                             + Fraction(47, 60) * tasa**k / (1 - tasa))


def log_intervalo(inverso, bits):
    """Extremos enteros para 2^bits por log((q+1)/(q-1))."""
    escala = 1 << bits
    numero, potencia, inferior = 0, inverso, 0
    while potencia < 4 * escala:
        inferior += (2 * escala) // ((2 * numero + 1) * potencia)
        numero += 1
        potencia *= inverso**2
    # El resto, antes de redondear, es < 2 escala/(potencia (1-q^-2)) <= 2/3.
    return inferior, inferior + numero + 1


def menor_desfase(bits):
    precision = 2 * bits + 48
    tres = log_intervalo(2, precision)
    dos = log_intervalo(3, precision)
    margen = 1 << (precision - bits)

    def error(p, q):
        return q * tres[0] - p * dos[1], q * tres[1] - p * dos[0]

    p, q, u, v = 1, 1, 2, 1
    while True:
        assert u * q - p * v == 1 and error(p, q)[0] >= margen and error(u, v)[1] <= -margen
        e, d = p + u, q + v
        lo, hi = error(e, d)
        if max(abs(lo), abs(hi)) < margen:
            return d, e, (p, q), (u, v)
        if lo >= margen:
            p, q = e, d
        elif hi <= -margen:
            u, v = e, d
        else:
            raise ArithmeticError('Aumente la precisión del intervalo de logaritmos.')


def contraste_decimales(bits, d, e, inferior, superior):
    """Contraste separado con ln decimal, vecinos y un margen holgado de redondeo."""
    with localcontext() as contexto:
        contexto.prec = max(60, bits + 30)
        dos, tres = Decimal(2).ln(), Decimal(3).ln()
        margen = Decimal(2) ** -bits
        holgura = Decimal(10) ** (-(contexto.prec - len(str(e)) - 4))
        for p, q in (inferior, superior):
            assert abs(q * tres - p * dos) > margen + holgura
        assert abs(d * tres - e * dos) < margen - holgura


def comprobar_palabras(largo):
    valores = [Fraction(256)]
    for h in range(1, largo + 1):
        valores = [z for v in valores for z in (v / 2, (3*v+1) / 2) if z > 256]
        # Una palabra viva con r impares tiene 2^h < (3+1/256)^r.
        candidatas = sum(comb(h, r) for r in range(h + 1)
                         if 2**h * 256**r < 769**r)
        assert len(valores) <= candidatas
    print(f'Palabras virtuales hasta {largo} pasos: {len(valores)} supervivientes a ese plazo.')


if __name__ == '__main__':
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--rampas', type=int, nargs='+', required=True)
    ap.add_argument('--palabras', type=int, required=True)
    args = ap.parse_args()
    if min(args.rampas) < 16 or args.palabras < 1:
        ap.error('Se necesitan rampas de al menos 16 y un plazo positivo.')
    comprobar_palabras(args.palabras)
    for t in args.rampas:
        j = (3 ** (t + 1)).bit_length() - 1
        for etiqueta, k in (('rampa', t - 4), ('progresión u>p', j - 3)):
            cota = cota_correccion(k)
            if cota >= Fraction(1, 4):
                print(f't={t}, {etiqueta}: la cota no llega a 1/4.')
                continue
            bits = (cota.denominator // cota.numerator).bit_length() - 1
            assert cota < Fraction(1, 2**bits)
            d, e, inferior, superior = menor_desfase(bits)
            contraste_decimales(bits, d, e, inferior, superior)
            print(f't={t}, {etiqueta}, K={k}, corrección logarítmica <2^(-{bits}).')
            print(f'Primer desfase dentro de esa franja: d={d}, e={e}.')
            print(f'Vecinos (reloj, impares): {inferior} y {superior}.')
