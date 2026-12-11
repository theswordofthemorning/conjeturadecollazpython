"""Certificado entero de Pandas para tramos sin repetición por encima de 1536."""

from argparse import ArgumentParser
from bisect import bisect_left
from fractions import Fraction


CORTE = 1536
INICIO = 9
HORIZONTE = 256
ESCALA = 32
PESO_COLA = 1024


def transiciones():
    # Cada entero representa el valor dividido por ESCALA; el último índice es desborde.
    valores = [i << e for e in range(23) for i in range(ESCALA, 2 * ESCALA)
               if i << e >= 4 * ESCALA]
    desborde = len(valores)

    def redondear(numerador, denominador):
        if numerador <= 4 * ESCALA * denominador:
            return -1
        techo = (numerador + denominador - 1) // denominador
        return bisect_left(valores, techo)

    hijos = [(redondear(v, 2), redondear((3 * CORTE + 1) * (v + ESCALA), 2 * CORTE))
             for v in valores]
    assert valores[0] == 4 * ESCALA and valores == sorted(set(valores))
    assert Fraction((3 * CORTE + 1) * (valores[-1] + ESCALA), 2 * CORTE * ESCALA) < 2**32
    hijos.append((desborde, desborde))
    return valores, hijos


def contar_adelante(hijos):
    palabras = [0] * len(hijos)
    palabras[0] = 1
    totales = []
    for _ in range(HORIZONTE):
        totales.append(sum(palabras))
        siguientes = [0] * len(hijos)
        for cantidad, ramas in zip(palabras, hijos):
            for destino in ramas:
                if destino >= 0:
                    siguientes[destino] += cantidad
        palabras = siguientes
    totales.append(sum(palabras))
    return totales


def coste_hacia_atras(valores):
    # Segundo cálculo en unidades 2^(-HORIZONTE). Redondeo por longitud binaria,
    # sin buscar en la tabla de transiciones del recorrido hacia delante.
    desborde = valores[-1] + 1

    def siguiente(numerador, denominador):
        if numerador <= 4 * ESCALA * denominador:
            return None
        entero = (numerador + denominador - 1) // denominador
        unidad = 1 << max(0, entero.bit_length() - ESCALA.bit_length())
        techo = ((entero + unidad - 1) // unidad) * unidad
        return min(techo, desborde)

    estados = valores + [desborde]
    ramas = {v: (siguiente(v, 2), siguiente((3 * CORTE + 1) * (v + ESCALA), 2 * CORTE))
             for v in valores}
    ramas[desborde] = (desborde, desborde)
    coste = {v: PESO_COLA for v in estados}
    for j in reversed(range(HORIZONTE)):
        precio = (1 << (HORIZONTE - j)) if j >= INICIO else 0
        coste = {v: precio + coste.get(a, 0) + coste.get(b, 0) for v, (a, b) in ramas.items()}
    return coste[4 * ESCALA]


def cotejar_palabras(totales):
    # Todas las palabras cortas, realizadas una a una por las semillas módulo 2^j.
    for j in range(1, 13):
        vivas = 0
        palabras = set()
        for x in range(2**j):
            v = Fraction(4)
            paridades = 0
            viva = True
            for k in range(j):
                impar = x % 2
                paridades |= impar << k
                if impar:
                    v = (v + 1) * Fraction(3 * CORTE + 1, 2 * CORTE)
                    x = 3 * x + 1
                else:
                    v /= 2
                x //= 2
                viva = viva and v > 4
            palabras.add(paridades)
            vivas += viva
        assert len(palabras) == 2**j and vivas <= totales[j]


def verificar():
    assert CORTE == 3 * 2**INICIO
    # Deriva del coste 32 log2(v/2) hasta la muerte, con v >= 4.
    assert (Fraction(3 * CORTE + 1, CORTE) * Fraction(5, 16))**16 < Fraction(1, 2)
    assert 32 * (32 - 1) < PESO_COLA
    valores, hijos = transiciones()
    totales = contar_adelante(hijos)
    cotejar_palabras(totales)
    numerador = sum(totales[j] << (HORIZONTE - j) for j in range(INICIO, HORIZONTE))
    numerador += PESO_COLA * totales[HORIZONTE]
    assert numerador == coste_hacia_atras(valores)
    masa = Fraction(numerador, 2**HORIZONTE)
    factor = 1 + Fraction(4 * (CORTE + 1), 3 * CORTE + 1)
    frontera = Fraction(2 * (INICIO + 1) + 1, CORTE)
    reciprocos = factor * (Fraction(7, 12) * masa + frontera) + Fraction(8, CORTE)
    assert masa < Fraction(54, 25) and reciprocos < Fraction(149, 50) < 3

    # Base independiente por recuento de operaciones del mapa abreviado.
    residuos = []
    for semilla in range(1, CORTE):
        x, impares, pasos = semilla, 0, 0
        while x != 1 and pasos < 1000:
            if x % 2:
                x = 3 * x + 1
                impares += 1
            x //= 2
            pasos += 1
        assert x == 1, semilla
        residuos.append(Fraction(2**pasos, semilla * 3**impares))
    maximo = max(residuos)
    assert maximo == Fraction(2**61, 993 * 3**32) < Fraction(4, 3)
    assert [n for n, r in enumerate(residuos, 1) if r == maximo] == [993]
    print(f"Estados ordinarios {len(valores)} y un desborde. Palabras vivas a 256 pasos {totales[-1]}.")
    print(f"Numerador sobre 2^256 de la cota de masa {numerador}.")
    print(f"Masa < 54/25. Recíprocos altos < 149/50. Máximo de 1..1535 {maximo} en 993.")


if __name__ == "__main__":
    ArgumentParser(description=__doc__).parse_args()
    verificar()
