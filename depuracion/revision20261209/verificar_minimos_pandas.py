"""Coste logarítmico por mínimos de sufijo en el mismo corte 393216 de Pandas."""

from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction as F
from math import factorial, lcm

from verificar_residuo_dos import K, certificado_bajo, pesos_sufijos


ESCALA = 256
NIVEL = 384
CAPAS = 32


def rejilla_y_capas():
    valores = [i << e for e in range(24) for i in range(ESCALA, 2*ESCALA)
               if i << e >= 2*ESCALA]

    def estado(a, b):
        if a <= 2*ESCALA*b:
            return -1
        return bisect_left(valores, (a+b-1)//b)

    desborde = len(valores)
    ramas = [(estado(v, 2), estado(3*v+ESCALA, 2)) for v in valores]
    ramas.append((desborde, desborde))
    assert F(3*valores[-1]+ESCALA, 2*ESCALA) < 2**32
    assert F(7, 8)**16 < F(1, 2)
    terminaciones = [1]*len(ramas)
    for _ in range(3):
        terminaciones = [sum(terminaciones[h] for h in par if h >= 0) for par in ramas]
    # En cada capa el primer hijo par muere; se conserva el índice del hijo impar.
    primeros = [estado(ESCALA*(7*CAPAS-3*j), 2*CAPAS) for j in range(CAPAS)]
    return ramas, terminaciones, primeros


def cota_logaritmica(inicio):
    corte = 3 << inicio
    ramas, terminaciones, primeros = rejilla_y_capas()
    pesos = pesos_sufijos()
    denominador = lcm(12, *(w.denominator for w in pesos))
    cobros = [int(pesos[t]*denominador) for t in terminaciones]
    inicial = [0]*len(ramas)
    for h in primeros:
        if h >= 0:
            inicial[h] += 1
    conteo = inicial.copy()
    total = 0
    for d in range(1, NIVEL):
        m = d+3
        if inicio <= m < NIVEL:
            total += sum(c*w for c,w in zip(conteo,cobros)) << (NIVEL-m)
        nuevo = [0]*len(conteo)
        for c,par in zip(conteo,ramas):
            for h in par:
                if h >= 0:
                    nuevo[h] += c
        conteo = nuevo
    terminal = 1024*(7*denominador//12)
    total += terminal*sum(conteo)
    coste = [terminal]*len(ramas)
    for d in reversed(range(1, NIVEL)):
        m = d+3
        unidad = (1 << (NIVEL-m)) if inicio <= m < NIVEL else 0
        coste = [unidad*w + sum(coste[h] for h in par if h >= 0) for w,par in zip(cobros,ramas)]
    assert total == sum(c*v for c,v in zip(inicial,coste))
    ocupacion = F(total, CAPAS*denominador*(1 << NIVEL))
    return F(2, corte//2-2) + F(corte,corte-2)*(F(2*inicio+3,corte) + ocupacion)


def verificar():
    cota_log = cota_logaritmica(K)
    assert F(37242,100000) < cota_log < F(37244,100000) < F(3,8)
    maximo,_ = certificado_bajo()
    t = F(3,8)
    exponencial = sum(t**j/factorial(j) for j in range(7)) + t**7/factorial(7)/(1-t/8)
    assert maximo*exponencial < F(73,40)
    print(f"Logaritmo alto <= {cota_log} < 3/8.")
    print(f"Residuo total <= {maximo*exponencial} < 73/40.")


if __name__ == "__main__":
    ArgumentParser(description=__doc__).parse_args()
    verificar()
