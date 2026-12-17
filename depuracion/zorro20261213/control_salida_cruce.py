"""Coste simultáneo del prefijo tras la racha. Aritmética racional exacta."""
from argparse import ArgumentParser
from fractions import Fraction
from control_visita_siete import trayectoria


def fases(ciclos):
    yield 0, 1, 1
    g = 17
    pares = 0
    for n in range(11*ciclos):
        if n >= 6:
            yield n, pares-3, g
        pares += 1-g % 2
        g = g//2 if g % 2 == 0 else (3*g-1)//2
    assert (g, pares) == (17, 4*ciclos)


def prueba(n, j, g, pasos):
    # Segundo cálculo con un representante positivo real en la clase binaria.
    modulo = 2**pasos
    a, b = 3**max(0, j), 3**max(0, -j)
    v = 2*modulo-pow(a, -1, modulo)
    x, u = trayectoria(a*v-1, pasos)
    y, w = trayectoria(b*v-g, pasos)
    inicial = j
    delta = g+Fraction(b, a)
    centro = 2
    for i in range(pasos+1):
        assert j == inicial+u[i]-w[i]
        if i < pasos:
            assert x[i] % 2 == centro % 2 and y[i] % 2 == delta.numerator % 2
        assert x[i]+centro == 3**u[i]*a*Fraction(v+Fraction(1, a), 2**i)
        assert y[i]+delta == 3**w[i]*b*Fraction(v+Fraction(1, a), 2**i)
        if j == 0:
            assert delta != centro and x[i] != y[i], (n, i)
        if i == pasos:
            return j
        impar = delta.numerator % 2
        j += centro % 2-impar
        delta = (3*delta-1)/2 if impar else delta/2
        centro = 1


def verificar(pasos, ciclos):
    rho = Fraction(369, 631)
    finales = [prueba(n, j, g, pasos) for n, j, g in fases(ciclos)]
    assert min(finales) > 0
    masa = sum(rho**j for j in finales)
    cola = 11*rho**(4*ciclos-4)/(1-rho**4)
    total = masa+cola
    print(f'{pasos} pasos, original y n=6..{11*ciclos-1}, niveles finales')
    print(*finales)
    print('Suma con la cola', total)
    assert 5*total < 2
    print('5 veces la suma es menor que 2')


if __name__ == '__main__':
    opciones = ArgumentParser(description=__doc__)
    opciones.add_argument('--pasos', type=int, required=True)
    opciones.add_argument('--ciclos', type=int, required=True)
    args = opciones.parse_args()
    if args.pasos < 8 or args.ciclos < 2:
        opciones.error('Elegir al menos ocho pasos y dos ciclos.')
    verificar(args.pasos, args.ciclos)
