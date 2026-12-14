"""Cotas por el peso de la ventana antes y después del último corte."""
from argparse import ArgumentParser
from fractions import Fraction
from math import ceil

from control_giros import LARGO
from control_peso import ESPERADOS, factor


LISTAS = {92: [], 94: range(8, 17), 96: range(8, 20), 98: range(7, 24), 100: range(6, 27)}


def verificar_cola(limite):
    coeficiente = 1
    acumulado = Fraction(1)
    for i in range(1, 49):
        razon = max(Fraction(1), Fraction(32, i))
        acumulado *= razon
        coeficiente = ceil(coeficiente*razon)
        assert acumulado <= coeficiente
    assert 48*coeficiente == 266638575961584
    assert 2**48 <= 3**32
    casos = 0
    for h in range(1, limite+1):
        for p in range(h+1):
            for r in range(101):
                if p <= r+max(0, h-48):
                    continue
                assert r < 48 and (r+1)*h <= 48*p
                assert min(32, r+1)*h <= 48*p
                assert r == 0 or p-1 > r-1+max(0, h-48)
                casos += 1
    print('Saldo, peso y margen |', casos, 'combinaciones en la cola | G48 =', coeficiente)
    return 48*coeficiente


def parejas(s, h):
    """Suma racional con redondeo por pareja, incluyendo el último tramo."""
    maximo = factor(h, h)*factor(h-1, h)
    razones = [factor(min(h, h*631//1000+i, s-i+max(0, h-48)), h) for i in range(s)]
    valor = 1
    for i in range(s-2, -1, -2):
        a, b = razones[i:i+2]
        valor = Fraction(ceil(1000*(1+a+min(maximo, a*b)*valor)), 1000)
    return valor


def individual(s, h):
    """Máximo por programación dinámica sin parejas ni redondeo.

    Se permite terminar tras cualquier tramo. En la cola el tiempo neto es ≤ 0.
    """
    razones = [factor(p, h) for p in range(h+1)]
    anterior = [Fraction(1)]*(h+1)
    for r in range(1, s+1):
        actual = [Fraction(0)]*(h+1)
        for p in range(min(h, r+max(0, h-48))+1):
            vecino = max(anterior[j] for j in (p-1, p+1) if 0 <= j <= h)
            actual[p] = 1+razones[p]*vecino
        anterior = actual
    return max(anterior[:h*631//1000+1])


def comprobar(limite):
    assert max(ESPERADOS[100]) <= limite
    cola = verificar_cola(limite)
    for s, lista in LISTAS.items():
        quedan = []
        cotas = []
        for h in range(1, limite+1):
            directo = individual(s, h)
            cota = parejas(s, h)
            assert directo <= cota
            coste = cota+cola
            periodo = (81+2*h)*coste
            cotas.append((int(periodo), h))
            if (1186+2*h)*coste >= 2**65 or periodo >= LARGO:
                quedan.append(h)
        assert quedan == list(lista)
        print(f's≤{s} | {len(quedan)} desplazamientos | {quedan} | máximo con b=80, índice | {max(cotas)}')
    print('Comparaciones con la recurrencia de un tramo |', len(LISTAS)*limite)


if __name__ == '__main__':
    argumentos = ArgumentParser(description=__doc__)
    argumentos.add_argument('--limite', type=int, required=True, choices=range(78, 129))
    comprobar(argumentos.parse_args().limite)
