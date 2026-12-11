"""Certificado entero del orden de las dos capacidades triangulares de Cigarras."""

import argparse
from collections import defaultdict, deque
from fractions import Fraction
from math import isqrt


def hijos(nivel, desplazamiento):
    if desplazamiento % 2 == 0:
        return ((nivel, desplazamiento // 2),
                (nivel, (3 * desplazamiento + 1 - 3**nivel) // 2))
    subida = (nivel + 1, (3 * desplazamiento + 1) // 2)
    if nivel == 0:
        return subida, (1, (1 - 3 * desplazamiento) // 2)
    return subida, (nivel - 1, (desplazamiento - 3**(nivel - 1)) // 2)


def certificado(escala, nivel_maximo, radio, maximo_repartos, altura=None, iniciales=None):
    """Cada unidad de ocupación envía una unidad a cada hijo y retira dos."""
    masa = defaultdict(int)
    ocupacion = defaultdict(int)
    cola = deque()
    en_cola = set()
    recompensa = 0
    repartos = 0

    def agregar(estado, cantidad):
        nivel, desplazamiento = estado
        if nivel == 0:
            estado = (0, abs(desplazamiento))
        if estado == (0, 0) or nivel == altura:
            return
        masa[estado] += cantidad
        if (abs(masa[estado]) >= 2 and nivel <= nivel_maximo
                and abs(desplazamiento) <= radio and estado not in en_cola):
            cola.append(estado)
            en_cola.add(estado)

    if iniciales is None:
        iniciales = {(2, -1): escala, (2, 1): -escala}
    for estado, cantidad in iniciales.items():
        agregar(estado, cantidad)
    while cola and repartos < maximo_repartos:
        estado = cola.popleft()
        en_cola.remove(estado)
        valor = masa[estado]
        mitad = abs(valor) // 2
        if mitad == 0:
            continue
        if valor < 0:
            mitad = -mitad
        masa[estado] -= 2 * mitad
        ocupacion[estado] += mitad
        nivel, desplazamiento = estado
        if nivel == 0 and desplazamiento % 2:
            recompensa += 2 * mitad
        for hijo in hijos(nivel, desplazamiento):
            agregar(hijo, mitad)
        repartos += 1
    return ocupacion, masa, recompensa, repartos


def extremos(masa, recompensa, escala, piso):
    inferior = superior = 64 * recompensa
    for (nivel, desplazamiento), valor in masa.items():
        potencia = 3**nivel
        numerador = 4 * potencia + abs(desplazamiento)
        raiz = isqrt(numerador // potencia)
        if raiz * raiz * potencia < numerador:
            raiz += 1
        techo = 28 * 64 + min(17 * nivel, 167) + raiz
        menor, mayor = sorted((valor * piso * 64, valor * techo))
        inferior += menor
        superior += mayor
    return Fraction(inferior, 64 * escala), Fraction(superior, 64 * escala)


def ejecutar(perfil, altura=None):
    if altura is not None and not 3 <= altura <= 12:
        raise ValueError("Las alturas individuales del certificado van de 3 a 12.")
    if perfil == "miniatura":
        parametros = (2**10, 4, 8, 2000)
    elif altura is None:
        parametros = (2**26, 12, 600000, 7000000)
    else:
        bits = 24 if altura == 12 else 23
        parametros = (2**bits, altura - 1, 600000, 4000000)
    escala = parametros[0]
    ocupacion, masa, recompensa, repartos = certificado(*parametros, altura=altura)
    pisos = (0, 3) if altura is None else (0,)
    intervalos = {piso: extremos(masa, recompensa, escala, piso) for piso in pisos}
    print("perfil", perfil, "altura", altura, "escala", escala, "repartos", repartos)
    print("ocupaciones no nulas", sum(valor != 0 for valor in ocupacion.values()))
    print("residuos no nulos", sum(valor != 0 for valor in masa.values()))
    print("recompensa firmada", recompensa, "sobre", escala)
    for piso, (inferior, superior) in intervalos.items():
        print("piso", piso, "extremos", inferior, superior)
    if perfil == "completo":
        inferior, superior = intervalos[0]
        assert Fraction(1, 32) < inferior <= superior < Fraction(3, 8)
        if altura is None:
            inferior, superior = intervalos[3]
            assert Fraction(3, 32) < inferior <= superior < Fraction(1, 3)
    return escala, ocupacion, masa, recompensa, intervalos


if __name__ == "__main__":
    analizador = argparse.ArgumentParser(description=__doc__)
    analizador.add_argument("perfil", choices=("miniatura", "completo"))
    analizador.add_argument("--altura", type=int, choices=range(3, 13))
    opciones = analizador.parse_args()
    ejecutar(opciones.perfil, opciones.altura)
