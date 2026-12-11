"""Clasifica los desvíos inversos de hasta diez pasos desde T(P), P=6n+3."""

from itertools import product


def clasificar(longitud_maxima):
    familias = []
    aislados = []
    for longitud in range(1, longitud_maxima + 1):
        factor = 2 ** (longitud - 1)
        for cola in product("DF", repeat=longitud - 1):
            palabra = "D" + "".join(cola)
            denominador, correctivo = 1, 0
            for letra in palabra:
                correctivo *= 2
                if letra == "F":
                    correctivo += denominador
                    denominador *= 3
            pendiente = 3 * factor - denominador
            margen = correctivo - factor
            if pendiente > 0:
                for p in range(3, (margen - 1) // pendiente + 1, 6):
                    a, resto = divmod(factor * (3 * p + 1) - correctivo, denominador)
                    if resto == 0 and 0 < a < p:
                        aislados.append((palabra, p, a))
            else:
                # La igualdad exigiría longitud=1 y un paso F, excluido por D.
                assert pendiente < 0 and denominador >= 9
                if margen % 3 == 0:
                    modulo = denominador // 3
                    residuo = margen // 3 * pow(factor, -1, modulo) % modulo
                    if residuo % 3 == 0:
                        familias.append((palabra, residuo, modulo))
    return familias, aislados


if __name__ == "__main__":
    familias, aislados = clasificar(10)
    assert familias == [("DDFDFFFFFF", 273, 729)]
    assert aislados == []
    print(familias, aislados)
