"""Contrasta el reloj afín con la regla de retorno y enumera ciclos de período acotado."""
import argparse
from fractions import Fraction
from itertools import chain, combinations_with_replacement, permutations


def componer(palabra):
    pendiente, constante, denominador = 1, 0, 1
    for k in palabra:
        constante = 3**k * constante + 7 * 2**(k + 2) * denominador
        pendiente *= 3**k
        denominador *= 2**(k + 4)
    return pendiente, constante, denominador


def devolver(x, k):
    divisor = 2**(k + 2)
    u, resto = divmod(x + 2, divisor)
    if resto or u % 2 == 0 or 3**k * u % 4 != 1:
        return None
    return (3**k * u - 1) // 4


def aplicar(x, palabra):
    for k in palabra:
        x = devolver(x, k)
        if x is None:
            break
    return x


def contar_ciclos(periodo):
    tope = 2 * periodo
    while 3**(tope + 1) < 2**(tope + 1 + 4 * periodo):
        tope += 1
    palabras = 0
    ciclos = []
    for grupo in combinations_with_replacement(range(2, tope - 2 * (periodo - 1) + 1), periodo):
        if sum(grupo) > tope:
            continue
        for palabra in set(permutations(grupo)):
            a, c, d = componer(palabra)
            palabras += 1
            X, resto = divmod(c, d - a)
            if resto == 0 and X > 2 and X % 3 == 1:
                assert aplicar(X - 2, palabra) == X - 2
                ciclos.append((palabra, X - 2))
    return tope, palabras, ciclos


def cotejar_reloj(palabra, limite):
    a, c, d = componer(palabra)
    # Incluye clases profundas aunque su primer representante exceda el límite.
    ejemplos = []
    for repeticiones in (1, 2, 5):
        modulo = d**repeticiones
        X = -c * pow(a - d, -1, modulo) % modulo
        X += modulo * ((1 - X) * pow(modulo, -1, 3) % 3 + 3)
        actual = X - 2
        for _ in range(repeticiones):
            actual = aplicar(actual, palabra)
            assert actual is not None
        producto = Fraction(1)
        suma_inversa = Fraction(0)
        menor, mayor = X - 2, 9 * (X - 2) + 2
        peso_menor = peso_mayor = pasos = 0
        for indice, k in enumerate(palabra * repeticiones, 1):
            for _ in range(k + 4):
                peso_menor += menor % 2
                peso_mayor += mayor % 2
                menor = (3*menor+1)//2 if menor % 2 else menor//2
                mayor = (3*mayor+1)//2 if mayor % 2 else mayor//2
            pasos += k + 4
            producto *= Fraction(3**k, 2**(k + 4))
            suma_inversa += 1 / producto
            delta = indice % 2
            sitio = min(menor, mayor)
            assert max(menor, mayor) == 9 * sitio + 2
            fondo = X + Fraction(7, 4) * suma_inversa
            normal_menor = Fraction(menor * 2**pasos, 3**peso_menor)
            normal_mayor = Fraction(mayor * 2**pasos, 3**peso_mayor)
            assert normal_menor == fondo - (2 - Fraction(2*delta, 9)) / producto
            assert normal_mayor == 9*fondo - (16 + 2*delta) / producto
        assert (actual + 2) / producto == X + Fraction(7, 4) * suma_inversa
        if repeticiones >= 2 and actual + 2 != X:
            longitud = len(palabra)
            peso = sum(palabra)
            assert 4 * 4**peso * 16**longitud <= (4*X + 7*longitud) * 3**peso
        ejemplos.append(X - 2)
    for x in chain(ejemplos, range(2, limite + 1, 3)):
        residuo = (a - d) * (x + 2) + c
        if not residuo:
            assert aplicar(x, palabra) == x
            continue
        actual = x
        while residuo % d == 0:
            actual = aplicar(actual, palabra)
            assert actual is not None
            residuo = a * (residuo // d)
            assert residuo == (a - d) * (actual + 2) + c
        assert aplicar(actual, palabra) is None


if __name__ == "__main__":
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--periodo-maximo", required=True, type=int)
    argumentos.add_argument("--limite", required=True, type=int)
    argumentos.add_argument("--palabra", nargs="+", required=True, type=int)
    datos = argumentos.parse_args()
    if min(datos.palabra) < 2 or datos.periodo_maximo < 1 or datos.limite < 2:
        argumentos.error("Se requiere k≥2, período positivo y límite≥2.")
    cotejar_reloj(datos.palabra, datos.limite)
    for n in range(1, datos.periodo_maximo + 1):
        print(n, *contar_ciclos(n))
