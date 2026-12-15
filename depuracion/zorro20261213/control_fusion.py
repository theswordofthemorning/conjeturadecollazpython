"""Primer retorno alto y cota 12 para la visita hasta la fusión equilibrada."""
from argparse import ArgumentParser
from fractions import Fraction

from control_aproximacion import BAJA, ENTRADA, SUBE, multiplicador
from control_coste import recuperar
from control_reinicios import paso


TRAMO = '011011011010101101101101101101101101101101101101001101'
ANTERIOR = SUBE+SUBE+BAJA+SUBE
OBJETIVO = Fraction(2**49, 3**30)


def entero(palabra, modulo):
    r = recuperar(palabra)
    salto = 1 << len(palabra)
    n = r+salto*(-r*pow(salto, -1, modulo) % modulo)
    assert n > 0 and n % modulo == 0
    return n


def limites(x, altura, pasos):
    # Entre dos impares se invierten de golpe todas las divisiones.
    # Las terminaciones sólo pares disminuyen estrictamente la ganancia.
    a, b = altura.numerator, altura.denominator
    pila = [(x, 0, b)]
    nodos = 0
    empates = []
    while pila:
        u, j, g = pila.pop()
        nodos += 1
        assert g <= a << j, (x, altura, j, u)
        if g == a << j:
            empates.append((j, u))
        if u % 3 == 0:
            continue
        k = 1 if u % 3 == 2 else 2
        while j+k <= pasos:
            if 3*g*3**(pasos-j-k) < a << pasos:
                break
            v, r = divmod((u << k)-1, 3)
            assert r == 0
            pila.append((v, j+k, 3*g))
            k += 2
    return nodos, empates


def final(pasos, modulo):
    w = OBJETIVO
    for bloque in (SUBE, BAJA, SUBE, SUBE):
        w /= multiplicador(bloque)
        assert Fraction(8, 3) < w < 3
    assert w*multiplicador(ANTERIOR) == OBJETIVO
    assert 3**ANTERIOR.count('1') >= modulo
    x = entero(ANTERIOR+TRAMO, modulo)
    for bit in ANTERIOR:
        assert x % 2 == int(bit)
        x = paso(x)
    y = 3*x+20
    print("Cuatro bloques previos, peso, resto de entrada",
          ANTERIOR, ANTERIOR.count('1'), x % modulo)
    p, q = 0, 1
    nodos = 0
    suelo, maximo = [], []
    for i in range(len(TRAMO)+1):
        u = OBJETIVO*Fraction(3**p, 2**i)
        v = OBJETIVO*Fraction(3**q, 2**i)
        suelo.append(u)
        maximo.append(max(u, v))
        cuenta, empates = limites(x, u, pasos)
        nodos += cuenta
        if i == 47:
            assert v == 12
            pico = y
        if i == 49:
            assert u == 3 and x % 6 == 4
            m = (x-1)//3
            assert m % 2 == 1 and 12*m+8 == pico
        if 50 <= i <= 49+pasos:
            assert empates == [(i-49, m)]
            z = m
            for _ in range(i-49):
                z = paso(z)
            assert z == x
        else:
            assert not empates
        assert (x+1 == y and p == q) == (i == 49)
        assert (x == y) == (i == 54)
        if i == len(TRAMO):
            assert i == 54 and p == q == 34
            break
        assert x % 2 == int(TRAMO[i])
        p, q = p+x % 2, q+y % 2
        x, y = paso(x), paso(y)
    assert min(suelo) > 1 and max(maximo) == 12 and maximo.count(12) == 1
    print("Pendiente de entrada, mínimo izquierdo, máximo común",
          OBJETIVO, min(suelo), max(maximo))
    print("Fechas de máximo derecho, retorno, visita y fusión", 47, 49, 50, 54)
    print("Pasos, módulo y nodos con saltos entre impares", pasos, modulo, nodos)


def ejemplos():
    # Verificación independiente por iteración física. Para 70 se toma el
    # resto binario mínimo. Los otros dos ejemplos usan el módulo ternario.
    prefijo = ENTRADA
    for vueltas in range(28):
        if vueltas in (0, 9, 27):
            palabra = prefijo+TRAMO
            k = len(prefijo)
            n = recuperar(palabra) if not vueltas else entero(palabra, 3**43)
            x, y = n, n+1
            p = q = 0
            visitas, retornos = [], []
            mayor = 0
            for i in range(len(palabra)+1):
                assert x >= n
                if max(x, y) > mayor:
                    mayor, fecha = max(x, y), i
                if i and x+1 == y and p == q:
                    retornos.append(i)
                if x % 3 == 2 and 2*x-1 < 3*n:
                    m = (2*x-1)//3
                    assert 0 < m < n and paso(m) == x
                    visitas.append((i, m))
                if i == len(palabra):
                    assert x == y and p == q
                    break
                assert x != y and x % 2 == int(palabra[i])
                p, q = p+x % 2, q+y % 2
                x, y = paso(x), paso(y)
            assert retornos == [k+49] and fecha == k+47
            if vueltas != 27:
                assert visitas == [(k+50, (mayor-8)//12)]
                assert mayor == 12*visitas[0][1]+8 < 12*n+8
            else:
                assert not visitas and mayor > 12*n+8
            print("Vueltas, n, R, H, M, visitas de un paso", vueltas, n,
                  retornos[0], len(palabra), mayor, visitas)
        prefijo += SUBE if multiplicador(prefijo+SUBE) < 3 else BAJA


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--pasos', type=int, required=True)
    args = parser.parse_args()
    if not 1 <= args.pasos <= 64:
        parser.error('Se controla de uno a 64 pasos')
    modulo = 3**43
    assert modulo > 12 << args.pasos
    final(args.pasos, modulo)
    ejemplos()
