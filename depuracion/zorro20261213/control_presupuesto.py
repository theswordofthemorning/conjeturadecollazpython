"""Suficiencia de las mismas cotas de los bloques con más pasos del visitante."""
from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache

from control_aproximacion import BAJA, CRITICO, ENTRADA, FINAL, PUENTE, SUBE
from control_coste import recuperar
from control_reinicios import paso


@lru_cache(None)
def limites(presupuesto, cota):
    # En j inversiones son admisibles a impares cuando 3^a ≤ cota·2^j.
    maximos = []
    empates = []
    potencia = cota.denominator
    a = 0
    for j in range(presupuesto+1):
        while 3*potencia <= cota.numerator << j:
            a += 1
            potencia *= 3
        maximos.append(a)
        empates.append(potencia == cota.numerator << j)
    return maximos, empates


def comprobar(x, anterior, presupuesto, cota, origen, salida):
    # En una primera visita el último paso no coincide con el del izquierdo.
    # En la fecha cero se admiten ambas inversiones. En la entrada interesa
    # también el término constante cuando la pendiente visitante empata.
    assert 1 <= cota < 10
    maximos, empates = limites(presupuesto, cota)
    pila = [(x, 0, 0)]
    cuenta = 0
    iguales = 0
    while pila:
        u, j, a = pila.pop()
        cuenta += 1
        assert a <= maximos[j]
        if a == maximos[j] and empates[j]:
            if origen:
                assert u >= origen
            if salida is not None:
                assert (salida, j, a) == (12, 4, 3)
                assert 27*u+23 == 16*x
                iguales += 1
        # Incluso eligiendo sólo impares en lo que queda, el máximo se
        # alcanza al final y no llega a la cota.
        if j == presupuesto or a+presupuesto-j < maximos[-1]:
            continue
        if j or anterior != 0:
            pila.append((2*u, j+1, a))
        if (j or anterior != 1) and u % 3 == 2:
            pila.append(((2*u-1)//3, j+1, a+1))
    if salida is not None:
        assert iguales == int(salida == 12)
    return cuenta


def verificar(presupuesto):
    # Cuando se consume la cifra número d ya se habría superado hasta
    # la mayor cota del tablero. Nunca se necesita leer la siguiente.
    modulo = 1
    digitos = 0
    while modulo <= 10 << presupuesto:
        modulo *= 3
        digitos += 1
    sitios = set()
    cuenta = 0

    def bloque(palabra, resto, minimo):
        nonlocal cuenta
        r = recuperar(palabra)
        salto = 1 << len(palabra)
        inicio = x = r+salto*((resto-r)*pow(salto, -1, modulo) % modulo)
        p = 0
        previo = None if palabra == ENTRADA else 1
        for i, bit in enumerate(palabra):
            a = int(bit)
            assert x % 2 == a
            cota = minimo*Fraction(3**p, 1 << i)
            origen = inicio if palabra == ENTRADA else 0
            salida = i if palabra == FINAL else None
            llave = x % modulo, previo, cota, origen, salida
            if llave not in sitios:
                cuenta += comprobar(x, previo, presupuesto, cota, origen, salida)
                sitios.add(llave)
            p += a
            previo = a
            x = paso(x)
        return x % modulo

    assert all(w.endswith('1') for w in (ENTRADA, SUBE, BAJA, PUENTE))
    interiores = [bloque(ENTRADA, 0, Fraction(1))]
    salidas = set()
    for t in interiores:
        for palabra in (SUBE, BAJA):
            r = bloque(palabra, t, Fraction(8, 3))
            if r not in interiores:
                interiores.append(r)
        salidas.add(bloque(PUENTE, t, Fraction(8, 3)))
    for t in sorted(salidas):
        bloque(FINAL, t, CRITICO)
    print("Presupuesto y cifras ternarias", presupuesto, digitos)
    print("Restos interiores y tras el puente", len(interiores), len(salidas))
    print("Sitios distintos y nodos de inversión", len(sitios), cuenta)
    print("Único empate por salida en (fecha local, pasos, peso)", 12, 4, 3)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--pasos", type=int, required=True)
    args = parser.parse_args()
    if args.pasos < 4:
        parser.error("El presupuesto de partida es cuatro")
    verificar(args.pasos)
