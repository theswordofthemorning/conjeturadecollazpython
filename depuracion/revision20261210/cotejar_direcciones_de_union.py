"""Numeración de la componente de 2 en el mapa de uniones, sin buscar órbitas."""
import argparse


def sitio(numero):
    if numero == 0:
        return 2
    y = 8
    for bit in bin(numero)[3:]:  # Tras el 1 inicial, que representa a 8.
        if bit == "0":
            y *= 4 if y % 9 == 2 else 16
        else:
            z = (2*y - 1) // 3
            duplicaciones = {2: 1, 8: 2, 11: 3, 17: 0, 20: 1, 26: 0}
            y = z * 2**duplicaciones[y % 27]
    return y


def arista(y):
    """Sitios físicos desde y inclusive, hasta la siguiente unión exclusive."""
    tramo = [y]
    while True:
        x = tramo[-1]
        z = x // 2 if x % 2 == 0 else (3*x + 1) // 2
        if z % 9 in (2, 8):
            return tramo, z
        tramo.append(z)
        assert len(tramo) <= 4


def cotejar(limite):
    unidades = set()
    for n in range(limite + 1):
        y = sitio(n)
        tramo, padre = arista(y)
        assert padre == sitio(n // 2)
        assert unidades.isdisjoint(tramo)
        unidades.update(tramo)
        assert n == 0 or sitio(4*n) == 64*y
        reconstruido = 0
        for i in range(n.bit_length()):
            camino, padre = arista(y)
            ultima_es_impar = camino[-1] % 2
            bit = 1 - ultima_es_impar if padre == 2 else ultima_es_impar
            reconstruido += bit * 2**i
            y = padre
        assert y == 2 and reconstruido == n
    return len(unidades)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limite", type=int, required=True)
    datos = parser.parse_args()
    if datos.limite < 0:
        parser.error("El límite debe ser no negativo.")
    print(datos.limite + 1, "direcciones;", cotejar(datos.limite), "unidades físicas")
