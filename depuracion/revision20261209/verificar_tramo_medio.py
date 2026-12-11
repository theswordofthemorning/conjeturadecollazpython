"""Cota de cinco descensos a la mitad entre 393216 y 12582912."""

from argparse import ArgumentParser
from fractions import Fraction as F
from math import factorial

from verificar_minimos_pandas import cota_logaritmica
from verificar_residuo_dos import B, certificado_bajo


SUPERIOR = 3 << 22
BITS = 16


def hasta_mitad(n, limite):
    x, impares = n, 0
    for pasos in range(1, limite+1):
        if x % 2:
            x = 3*x+1
            impares += 1
        x //= 2
        if 2*x <= n:
            return pasos, impares
    return None


def impares_acelerados(n):
    # Atravesar la mitad durante una cadena de divisiones no cambia el
    # recuento impar. Todas las cadenas se calculan por su valuación binaria.
    x, impares = n, 0
    while 2*x > n and impares <= 1000:
        if x % 2:
            x = 3*x+1
            impares += 1
        x //= x & -x
    assert 2*x <= n
    return impares


def cobertura_intermedia():
    modulo = 1 << BITS
    assert B % modulo == 0 and SUPERIOR == 32*B
    clases, individuales, maximo = 0, 0, 0
    for r in range(modulo):
        primero = B+r
        testigo = hasta_mitad(primero, BITS)
        if testigo is not None:
            d, o = testigo
            if 2*3**o <= 2**d:
                # En d pasos el incremento de la imagen al sumar 2^BITS
                # es entero, vale 2^(BITS-d) 3^o y no supera medio módulo.
                ultimo = SUPERIOR-modulo+r
                assert impares_acelerados(primero) == o and impares_acelerados(ultimo) <= o
                clases += 1
                maximo = max(maximo, o)
                continue
        for n in range(primero, SUPERIOR, modulo):
            testigo = hasta_mitad(n, 1000)
            assert testigo is not None, n
            assert impares_acelerados(n) == testigo[1]
            individuales += 1
            maximo = max(maximo, testigo[1])
    assert clases*((SUPERIOR-B)//modulo)+individuales == SUPERIOR-B
    assert (clases, individuales, maximo) == (59726, 1080660, 195)
    return clases, individuales, maximo


def verificar():
    clases, individuales, maximo = cobertura_intermedia()
    modulo = 1 << BITS
    alto = cota_logaritmica(22)
    assert alto < F(279,1000)
    # Cinco mitades desde y<SUPERIOR llevan por debajo de B. Al primer
    # cruce de B se trunca incluso si ocurre dentro de uno de los bloques.
    t = F(279,1000) + F(5*maximo, 3*B)
    exp_cota = sum(t**j/factorial(j) for j in range(7)) + t**7/factorial(7)/(1-t/8)
    p,_ = certificado_bajo()
    assert exp_cota*p < F(5,3)
    assert sum(F(279,1000)**j/factorial(j) for j in range(7)) + F(279,1000)**7/factorial(7)/(1-F(279,8000)) < F(4,3)
    print(f"Clases {clases} de {modulo}; inicios individuales {individuales}; cobertura {SUPERIOR-B}.")
    print(f"Máximo certificado de impares por bloque {maximo}; cinco bloques.")
    print(f"Log alto < 279/1000. Residuo global <= {exp_cota*p} < 5/3.")
    print("Una órbita que nunca llega a 1 no puede entrar bajo el corte superior; producto sin repetición < 4/3.")


if __name__ == "__main__":
    ArgumentParser(description=__doc__).parse_args()
    verificar()
