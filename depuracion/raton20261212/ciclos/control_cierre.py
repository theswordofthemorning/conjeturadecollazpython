"""Comparación por estados (saldo, peso actual, peso final) para Camaleonas."""
from argparse import ArgumentParser
from fractions import Fraction
from math import ceil

from control_giros import LARGO
from control_peso import factor


def comprobar_cola(limite):
    assert 2**26 < 3**17 and limite <= 26
    assert 631*limite//1000 <= 16
    g = [1]
    for j in range(-16, 26):
        g.append(ceil(Fraction(17*g[-1], min(17, max(1+j, -j)))))
    assert g[-1] == 18575670327556
    estados = 0
    for h in range(1, limite+1):
        for t in range(631*h//1000+1):
            for p in range(h+1):
                for r in range(abs(t-p), t+p):
                    k = r+16-t
                    assert 0 <= k <= 41 and r < 42
                    assert 17*g[k] <= min(17, p)*g[k+1]
                    assert r == 0 or t+p-1 > r-1
                    estados += 1
    print('Estados de cola |', estados, '| G42 =', g[-1], '| coeficiente =', 42*g[-1])
    return 42*g[-1]


def cota(s, h):
    valores = [Fraction(1)]
    for k in range(1, s+1):
        # Mayor peso compatible con el saldo y su paridad, por enumeración.
        p = max(j for j in range(h+1) if j <= min(k, s-k) and (j-k)%2 == 0)
        valores.append(Fraction(ceil(1000*(1+factor(p, h)*valores[-1])), 1000))
    return valores


def por_estados(s, h, t, cotas):
    """Sin desplazar el saldo, sin redondear y admitiendo terminación temprana."""
    factores = [factor(p, h) for p in range(h+1)]
    anterior = {}
    estados = ceros = 0
    for r in range(s+1):
        actual = {}
        for p in range(h+1):
            if abs(p-t) > min(s-r, r) or (p-t-r)%2:
                continue
            if p+t > r:
                valor = Fraction(0)
            else:
                salidas = [anterior[q] for q in (p-1, p+1) if q in anterior]
                valor = 1+factores[p]*max(salidas, default=Fraction(0))
                assert valor <= cotas[r-t]
                if r == t:
                    assert p == 0 and valor == 1
                    ceros += 1
            actual[p] = valor
            estados += 1
        anterior = actual
    assert anterior[t] <= cotas[s]
    return estados, ceros


def comprobar(limite):
    assert limite == 26
    cola = comprobar_cola(limite)
    total = casos = ceros = 0
    for s in (98, 100):
        quedan = []
        periodos = []
        for h in range(1, limite+1):
            valores = cota(s, h)
            for t in range(631*h//1000+1):
                cantidad, borde = por_estados(s, h, t, valores)
                total += cantidad
                casos += 1
                ceros += borde
            coste = valores[-1]+cola
            assert (1186+2*h)*coste < 2**65
            periodo = (81+2*h)*coste
            periodos.append((int(periodo), h))
            if periodo >= LARGO:
                quedan.append(h)
        assert quedan == ([] if s == 98 else list(range(7, 13)))
        print(f's≤{s} | {quedan} | máximo con b=80, índice | {max(periodos)}')
    assert ceros == casos
    print('Combinaciones de presupuesto, ancho y peso final |', casos,
          '| estados |', total, '| casos de saldo igual al peso final con p=0 |', ceros)


if __name__ == '__main__':
    argumentos = ArgumentParser(description=__doc__)
    argumentos.add_argument('--limite', type=int, required=True, choices=[26])
    comprobar(argumentos.parse_args().limite)
