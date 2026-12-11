"""Optimización exacta con un trit adicional visible por entrada impar."""
import argparse
from fractions import Fraction


def opciones(y):
    # Se conserva j=2 para contrastar el borde de la cota que domina j≥2.
    coste_previo = 0
    for j in range(3):
        z = (2*y - 1) // 3
        mitades = 0
        while z % 9 not in (2, 8):
            z *= 2
            mitades += 1
        yield j, coste_previo + mitades + 1, z % 9
        salto = 2 if y % 9 == 2 else 4
        coste_previo += salto
        y *= 2**salto


def cotejar(horizonte):
    futuros = {2: Fraction(0), 8: Fraction(0)}
    for n in range(1, horizonte + 1):
        nuevos = {}
        for tipo in (2, 8):
            suma = 0
            for r in range(tipo, 27, 9):
                candidatos = [(c + futuros[t], j) for j, c, t in opciones(r)]
                minimo, decision = min(candidatos)
                assert decision == int(r == 11)
                suma += minimo
            nuevos[tipo] = suma / 3
        assert nuevos[2] == Fraction(7, 3) + (n-1)*Fraction(19, 9)
        assert nuevos[8] == Fraction(5, 3) + (n-1)*Fraction(19, 9)
        futuros = nuevos
    return futuros


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--horizonte", type=int, required=True)
    datos = parser.parse_args()
    if datos.horizonte < 1:
        parser.error("Se requiere un horizonte positivo.")
    print(cotejar(datos.horizonte))
