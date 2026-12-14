"""Controles de sumación parcial, desplazamiento y solapamiento."""
from argparse import ArgumentParser
from itertools import combinations_with_replacement, product
from math import lcm


def pesos(z, n):
    escala = lcm(*range(z, z+n))
    return escala, [escala//(z+t) for t in range(n)]


def sumacion(n):
    cuentas = 0
    ceros = 0
    tablas = {}
    # La sumación es válida para cualquier función con prefijos acotados.
    # Los valores elegidos son -3/5, 0 y 1. No se sustituye beta en un teorema.
    for fila in product((-3, 0, 5), repeat=n):
        parcial = techo = 0
        for valor in fila:
            parcial += valor
            techo = max(techo, parcial)
        z = max(1, (techo+4)//5)
        if z not in tablas:
            tablas[z] = pesos(z, n)
        escala, costes = tablas[z]
        suma = sum(f*w for f, w in zip(fila, costes))
        assert (suma-5*escala)*(z+n) <= (parcial-5*z)*escala
        assert suma <= 5*escala
        ceros += int(techo == 0)
        cuentas += 1
    print('Palabras de cargos', cuentas, 'con techo cero', ceros)


def cubiertas(n):
    intervalos = [(i, j-i) for i in range(n+1) for j in range(i, n+1)]
    recuentos = solapados = vacios = 0
    for h in [1, 3, 33]:
        z = h+2
        escala, coste = pesos(z, n)
        for par in combinations_with_replacement(intervalos, 2):
            conjunto = set(par)
            cubiertos = {t for u, l in conjunto for t in range(u, u+l)}
            ampliados = {t for u, l in conjunto for t in range(max(0, u-h), u+l)}
            anteriores = [any(u <= t+h and t < u+l for u, l in conjunto) for t in range(n+1)]
            assert [t for t in range(n) if anteriores[t]] == sorted(ampliados)
            assert len(ampliados-cubiertos) <= h*len(conjunto)
            assert sum(a != b for a, b in zip(anteriores, anteriores[1:])) <= 2*len(conjunto)
            masa = sum(coste[t] for t in cubiertos)
            assert masa <= sum(sum(coste[u:u+l]) for u, l in conjunto)
            extra = sum(coste[t] for t in ampliados-cubiertos)
            assert extra <= sum(coste[:h*len(conjunto)])
            for k in (1, 2, 7, 19):
                assert k*extra <= escala*(k*k+h*len(conjunto))
            solapados += int(len(cubiertos) < sum(l for _, l in conjunto))
            vacios += int(not cubiertos)
            recuentos += 1
    print('Cubiertas', recuentos, 'solapadas', solapados, 'de unión vacía', vacios)


def ejecutar(n):
    if not __debug__ or not 1 <= n <= 13:
        raise ValueError('Usar controles activos y longitud de 1 a 13')
    print('Longitud', n)
    sumacion(n)
    cubiertas(n)
    for z in range(1, 2*n+1):
        for w in range(4*n+1):
            escala, fila = pesos(z, n+w)
            for t in range(n+1):
                assert z*(sum(fila[:t])-sum(fila[w:w+t])) <= w*escala
    print('Desplazamientos', 2*n*(4*n+1)*(n+1))


if __name__ == '__main__':
    parser = ArgumentParser()
    parser.add_argument('--longitud', required=True, type=int)
    ejecutar(parser.parse_args().longitud)
