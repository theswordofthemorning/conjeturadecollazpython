"""Certifica el cambio de medida para el descenso y el primer menor equilibrado."""
import argparse
from fractions import Fraction
from cotejar_clase_completa import palabras


def prefijos(h):
    modulo = 2**h
    por_residuo = {}
    for s,b in palabras(h):
        x = (-b*pow(3**s, -1, modulo))%modulo
        por_residuo[x] = s, Fraction(b+modulo,3**s)-1
    base = []
    for x in range(modulo):
        y = x
        q = Fraction(1)
        u = Fraction(0)
        s = 0
        descendio = False
        for _ in range(h):
            if y % 2:
                y = 3*y+1
                q *= Fraction(2,3)
                s += 1
            else:
                u += q
                q *= 2
            y //= 2
            descendio |= q > 1
        assert (s,u) == por_residuo[x]
        base.append((s,q,u,descendio))
    return base


def techo_acotado(valor, escala):
    return min(escala,-(-valor*escala).__floor__())


def certificado(h, radio, p):
    base = prefijos(h)
    escala = 2**20
    media = (1-p)/(1-2*(1-p)-2*p/3)
    pesos = [p.numerator**s*(p.denominator-p.numerator)**(h-s) for s in range(h+1)]
    riesgo_descenso = riesgo_mayor = 0
    for x,(s,q,u,descendio) in enumerate(base):
        umbral = min([Fraction(radio+1)] +
                     [d+base[(x+d)%len(base)][2] for d in range(1,radio+1)])
        riesgo_descenso += pesos[s]*(escala if descendio else techo_acotado(q,escala))
        riesgo_mayor += pesos[s]*(escala if umbral <= u else techo_acotado(q*media/(umbral-u),escala))
    denominador = escala*p.denominator**h
    restan = denominador-riesgo_descenso-riesgo_mayor
    print(f"p={p}, h={h}, {len(base)} residuos, radio={radio}, escala={escala}.")
    for nombre,masa in [('sin descenso',denominador-riesgo_descenso),
                        ('sin menor',denominador-riesgo_mayor),('intersección',restan)]:
        print(f"  {nombre}: al menos {1000000*masa//denominador} por millón.")
    if (h, radio, p) == (16,12,Fraction(193,250)):
        assert 10000*restan >= denominador
    assert 3**609*1000**1000 < (2*977)**1000
    assert 1000**2000 < (2*977)**1000*609**609*391**391
    print('Ambos extremos del corte 609/1000 son menores que 977/1000.')


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--horizonte',type=int,required=True)
    p.add_argument('--radio',type=int,required=True)
    p.add_argument('--sesgo',type=Fraction,required=True)
    args = p.parse_args()
    if args.horizonte < 1 or args.radio < 1 or not Fraction(3,4) < args.sesgo < 1:
        p.error('Se requieren horizonte y radio positivos y un sesgo entre 3/4 y 1.')
    certificado(args.horizonte,args.radio,args.sesgo)
