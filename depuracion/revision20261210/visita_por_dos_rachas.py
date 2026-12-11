"""Decide una visita con dos rachas impares a T(X) para X impar múltiplo de 3."""

import argparse


def cota_cima_mas_uno(cota):
    longitud = cota.bit_length() - 1
    return cota * 3**longitud // 2**longitud


def buscar(origen):
    """Devuelve (menor, a, g, b, i) para O^a E^g O^b E^i, o None."""
    if origen <= 0 or origen % 6 != 3:
        raise ValueError("El origen debe ser positivo y congruente a 3 módulo 6.")
    destino = (3 * origen + 1) // 2
    primera = cota_cima_mas_uno(origen)
    segunda = cota_cima_mas_uno(primera)
    cima = 2 * destino
    i = 1
    while cima < segunda:
        intermedio = cima
        b = 0
        while intermedio % 3 == 2:
            intermedio = (2 * intermedio - 1) // 3
            b += 1
            anterior = 2 * intermedio
            g = 1
            while anterior < primera:
                menor = anterior
                a = 0
                while menor % 3 == 2:
                    menor = (2 * menor - 1) // 3
                    a += 1
                    if menor < origen:
                        return menor, a, g, b, i
                anterior *= 2
                g += 1
        cima *= 2
        i += 1
    return None


if __name__ == "__main__":
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("origen", type=int)
    origen = argumentos.parse_args().origen
    print(buscar(origen))
