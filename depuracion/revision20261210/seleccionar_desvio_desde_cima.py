"""Busca la primera cita por antecesores impares, con un presupuesto de mitades."""

from argparse import ArgumentParser
from fractions import Fraction


def buscar_con_reloj(cima, umbral, presupuesto):
    """Extiende el selector a presupuestos arbitrarios mediante la cota física."""
    actual = cima
    pares = impares = aditivo = 0
    for reloj in range(1, 6 * presupuesto + 1):
        if actual % 2:
            actual = (3 * actual + 1) // 2
            impares += 1
            aditivo *= 3
            continue  # El mínimo inverso impar se conserva.
        pares += 1
        if pares > presupuesto:
            break
        aditivo += 2 ** (reloj - 1)
        actual //= 2
        origen = actual
        while origen % 3 == 2:
            origen = (2 * origen - 1) // 3
        if origen < umbral:
            referencia = 1 + Fraction(aditivo, 3**impares)
            return reloj, pares, referencia, origen
    return None


def seleccionar(s, d, presupuesto):
    if s < 1 or d < 1 or d % 3 == 0 or 3**s * d % 4 != 1 or presupuesto < 1:
        raise ValueError("Se requiere un parámetro residual válido y presupuesto positivo")
    umbral = 2**(s + 1) * d - 1
    sitio = (3**(s + 2) * d - 1) // 4
    t = (sitio + 1 & -(sitio + 1)).bit_length() - 1
    v = (sitio + 1) // (3 * 2**t)
    cima = 3**(t + 1) * v - 1
    if 2**presupuesto >= 3**(t + 1) or 2**(presupuesto + s + t + 3) > 3**(s + t + 2):
        return buscar_con_reloj(cima, umbral, presupuesto)

    referencias = {(-cima - 1) % 2**i + 1 for i in range(1, presupuesto + 1)}
    mejor = None
    for referencia in referencias:
        sombra = referencia
        actual = cima
        pares = impares = 0
        while sombra != 1 and pares <= presupuesto and sombra % 2 == actual % 2:
            if sombra % 2:
                sombra = (3 * sombra - 1) // 2
                actual = (3 * actual + 1) // 2
                impares += 1
            else:
                sombra //= 2
                actual //= 2
                pares += 1
        if sombra != 1 or pares > presupuesto:
            continue
        origen = actual
        while origen % 3 == 2:
            origen = (2 * origen - 1) // 3
        if origen < umbral:
            cita = (pares + impares, pares, referencia, origen)
            if mejor is None or cita < mejor:
                mejor = cita
    return mejor


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    for nombre in ("s", "d", "presupuesto"):
        parser.add_argument(nombre, type=int)
    args = parser.parse_args()
    print(seleccionar(args.s, args.d, args.presupuesto))
