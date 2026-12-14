"""Cotejo finito de METODOS_PARA_X.md. Python 3, sin paquetes externos."""

import argparse
from fractions import Fraction


def atajo(n):
    return n // 2 if n % 2 == 0 else (3 * n + 1) // 2


def avanzar(n, pasos):
    for _ in range(pasos):
        n = atajo(n)
    return n


def cotejar_grafo():
    # Las dos extensiones con paridades distintas de cada unidad módulo 27.
    unidades = {x for x in range(27) if x % 3}
    aristas = {(n % 27, n % 2): atajo(n) % 27
               for n in range(54) if n % 3}
    assert len(aristas) == 2 * len(unidades)
    assert aristas[26, 1] == 26 and aristas[26, 0] == 13
    assert aristas[13, 0] == aristas[13, 1] == 20
    sitios = unidades - {13, 20, 26}
    for _ in range(3):
        sitios &= {aristas[x, p] for x in sitios for p in (0, 1)}
    assert sitios == unidades - {5, 10, 13, 16, 20, 26}
    caminos = [[x] for x in sitios]
    for paso, paridad in enumerate([1, 1, 0, 0], start=1):
        caminos = [ruta + [aristas[ruta[-1], paridad]] for ruta in caminos
                   if aristas[ruta[-1], paridad] in sitios]
        if paso == 2:
            assert {x[-1] for x in caminos} == {17}
    assert all(aristas[x, 1] not in sitios for x in (17, 22))
    assert sorted(caminos) == [
        [1, 2, 17, 22, 11], [7, 11, 17, 22, 11],
        [19, 2, 17, 22, 11], [25, 11, 17, 22, 11],
    ]
    print("Dos impares consecutivos en el grafo reducido:", sorted(caminos))


def cotejar_salidas(vueltas, muestras):
    # Salida de #eval listaAbiertas.filter en Contraofensiva.lean (ver nota).
    abiertas = {327675, 524271, 458751, 393199, 327679, 196603, 131055, 65535,
                524283, 393211, 524287, 589807, 131067, 262143, 327663}
    vistos = set()
    total = 0
    for g, largo, impares, bits in [(1, 1, 1, 2), (5, 3, 2, 5), (17, 11, 7, 7)]:
        primero = (16 + largo - 1) // largo
        masa = Fraction(1, 2 ** (primero * largo + bits - 16))
        masa /= 1 - Fraction(1, 2 ** largo)
        print("Referencia", -g, "fracción por clase", masa)
        for r in range(primero, primero + vueltas):
            a, u = largo * r, impares * r
            for rho in (0, 1, 3, 6, 7):
                modulo = 9 * 2 ** bits
                # Enumeración directa de q en un período, sin logaritmos discretos.
                candidatos = []
                for q in range(1, modulo, 2):
                    if (2 ** a * q - g) % 9 != rho:
                        continue
                    if g == 1:
                        sirve = (3 ** (r - 1) * q) % 4 == 3
                    else:
                        sirve = (3 ** u * q - g) % (2 ** bits) == 2 ** (bits - 1)
                    if sirve:
                        candidatos.append(q)
                assert len(candidatos) == 1
                for i in range(muestras):
                    q = candidatos[0] + i * modulo
                    n = 2 ** a * q - g
                    b = u - 1 if g == 1 else u
                    m = 2 ** b * q - 1
                    assert 1 <= m < n and n % 9 == rho
                    assert (n + g) % (2 ** (a + 1)) == 2 ** a
                    vistos.add(n % 589824)
                    assert avanzar(n, a) == 3 ** u * q - g
                    assert avanzar(m, b) == 3 ** b * q - 1
                    assert avanzar(n, a + bits) == avanzar(m, b + bits)
                    total += 1
    assert vistos == abiertas
    print("Restos del certificado", len(vistos), "parejas comprobadas", total)


if __name__ == "__main__":
    parametros = argparse.ArgumentParser(description=__doc__)
    parametros.add_argument("--vueltas", type=int, required=True)
    parametros.add_argument("--muestras", type=int, required=True)
    opciones = parametros.parse_args()
    if min(opciones.vueltas, opciones.muestras) < 1:
        parametros.error("Ambos parámetros deben ser positivos.")
    cotejar_grafo()
    cotejar_salidas(opciones.vueltas, opciones.muestras)
