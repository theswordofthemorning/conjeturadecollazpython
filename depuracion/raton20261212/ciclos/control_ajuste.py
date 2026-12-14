"""Control del último descarte mediante transiciones de peso con duración variable."""
from argparse import ArgumentParser
from fractions import Fraction
from math import ceil

from control_giros import LARGO, TOPE


def cierre(d):
    g = 1
    for i in range(-16, d):
        minimo = min(17, max(i+1, -i))
        g = ceil(Fraction(17*g, minimo))
    return (d+d*631//1000)*g


def precios(d, s):
    tabla = [Fraction(1)]
    for k in range(1, s+1):
        p = max(i for i in range(d+1) if (k-i)%2 == 0 and i <= min(k, s-k))
        anterior = tabla[-1]
        lleno = 1+Fraction(317*max(1, p), 200*d)*anterior
        tabla.append(Fraction(ceil(1000*max(anterior, lleno)), 1000))
    return tabla


def dinamica(d, s, t, tabla):
    """Precios reales de la recurrencia sin redondear, con los dos extremos y el punto medio."""
    razones = [Fraction(317*max(p, 1), 200*d) for p in range(d+1)]
    anterior = {}
    casos = 0
    for r in range(s+1):
        actual = {}
        for p in range(d+1):
            if abs(p-t) > min(r, s-r) or (p+r-t)%2:
                continue
            if p+t > r:
                actual[p] = Fraction(0)
                continue
            candidatos = [anterior[q] for q in (p-1, p+1) if q in anterior]
            futuro = max(candidatos, default=Fraction(0))
            extremos = max(futuro, 1+razones[p]*futuro)
            medio = (1+(1+razones[p])*futuro)/2
            assert medio <= extremos <= tabla[r-t]
            actual[p] = extremos
            casos += 1
        anterior = actual
    assert anterior[t] <= tabla[s]
    return casos


def verificar(s):
    assert 21000+Fraction(TOPE, 2**54) < Fraction(3*2**76*15, 10**20)
    estados = 0
    limites = []
    print('d | coeficiente de cola | cota de n con b=1185 | b=80 | b=76')
    for d in range(7, 13):
        tabla = precios(d, s)
        for t in range(631*d//1000+1):
            estados += dinamica(d, s, t, tabla)
        cola = cierre(d)
        suma = sum(range(1, d+1))
        altura = 1+d+Fraction(suma, d)
        cotas = [(b+altura)*(tabla[-1]+cola) for b in (1185, 80, 76)]
        assert all(x < y for x, y in zip(cotas, (2**65, TOPE, LARGO)))
        print(d, cola, *(int(x) for x in cotas), sep=' | ')
        limites.append((int(cotas[-1]), d))
    mayor, distancia = max(limites)
    print('Estados antes de la cola |', estados)
    print('Máximo entero |', mayor, '| d =', distancia, '| separación del mínimo |', LARGO-mayor)


if __name__ == '__main__':
    argumentos = ArgumentParser(description=__doc__)
    argumentos.add_argument('--saldo', type=int, required=True, choices=[100])
    verificar(argumentos.parse_args().saldo)
