"""Comprueba las desigualdades de Farey con intervalos racionales para ln."""
from fractions import Fraction

from cotejar_rachas_afinadas import logaritmo_reducido


def main():
    dos_inf, dos_sup = logaritmo_reducido(Fraction(2), 55)
    mitad_inf, mitad_sup = logaritmo_reducido(Fraction(3, 2), 55)
    tres_inf, tres_sup = dos_inf + mitad_inf, dos_sup + mitad_sup
    filas = [
        (4912740, 7621, 12079, 665, 1054),
        (700000000000, 79335, 125743, 111202, 176251),
        (28000000000000000000, 397573379, 630138897, 6189245291, 9809721694),
    ]
    for suelo, a, b, c, d in filas:
        margen = Fraction(1, 3 * suelo)
        assert b * c - a * d == 1
        assert a * (tres_sup + margen) < b * dos_inf
        assert d * dos_sup < c * tres_inf
        impares, pasos = a + c, b + d
        assert impares * tres_sup < pasos * dos_inf
        assert pasos * dos_sup < impares * (tres_inf + margen)
        print(f"N={suelo}, plazo={pasos - 1}, primer par compatible (k,s)=({pasos},{impares})")


if __name__ == "__main__":
    main()
