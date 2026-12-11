"""Reconstruye el certificado de ocupación desde parejas físicas de Collatz."""

import argparse
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache

from certificar_brecha import ejecutar


def paso(x):
    return (3 * x + 1) // 2 if x % 2 else x // 2


def hijo_fisico(nivel, desplazamiento, x):
    y = 3**nivel * x + desplazamiento
    diferencia = nivel + y % 2 - x % 2
    primero, segundo = paso(x), paso(y)
    if diferencia < 0:
        primero, segundo = segundo, primero
        diferencia = -diferencia
    resto = segundo - 3**diferencia * primero
    return diferencia, abs(resto) if diferencia == 0 else resto


def techo_raiz(nivel, desplazamiento):
    potencia = 3**nivel
    objetivo = 4 * potencia + abs(desplazamiento)
    bajo, alto = 0, 2
    while potencia * alto**2 < objetivo:
        alto *= 2
    while alto - bajo > 1:
        medio = (alto + bajo) // 2
        if potencia * medio**2 >= objetivo:
            alto = medio
        else:
            bajo = medio
    return alto


def reconstruir(escala, ocupacion, nivel_maximo, altura, pisos):
    residuo = defaultdict(int, {(2, -1): escala, (2, 1): -escala})
    recompensa = 0
    for (nivel, desplazamiento), peso in ocupacion.items():
        assert 0 <= nivel <= nivel_maximo
        assert nivel != 0 or desplazamiento > 0
        residuo[nivel, desplazamiento] -= 2 * peso
        for bit in (0, 1):
            hijo = hijo_fisico(nivel, desplazamiento, bit)
            residuo[hijo] += peso
            if nivel == 0 and hijo[0] == 1:
                recompensa += peso
    # El nivel tiene deriva media igual al indicador de salida.
    assert sum(nivel * peso for (nivel, _), peso in residuo.items()) == recompensa
    assert sum(residuo.values()) == 0
    residuo.pop((0, 0), None)
    if altura is not None:
        residuo = {e: v for e, v in residuo.items() if e[0] != altura}
    bajas = {piso: 64 * recompensa for piso in pisos}
    altas = bajas.copy()
    for (nivel, desplazamiento), peso in residuo.items():
        alto = 1792 + min(167, 17 * nivel) + techo_raiz(nivel, desplazamiento)
        for piso in pisos:
            if peso < 0:
                bajas[piso] += peso * alto
                altas[piso] += peso * 64 * piso
            else:
                bajas[piso] += peso * 64 * piso
                altas[piso] += peso * alto
    intervalos = {piso: (Fraction(bajas[piso], 64 * escala),
                         Fraction(altas[piso], 64 * escala)) for piso in pisos}
    return residuo, recompensa, intervalos


def cotejar_altura_tres(desplazamiento, radio, plazo):
    """Cuenta palabras hasta alcanzar 3, morir, salir del radio o vencer el plazo."""
    @lru_cache(maxsize=None)
    def hijos_directos(estado):
        return tuple(hijo_fisico(*estado, bit) for bit in (0, 1))

    vivos = {(2, desplazamiento): 1}
    exitos = muertos = exteriores = 0
    for _ in range(plazo):
        exitos *= 2
        muertos *= 2
        exteriores *= 2
        siguientes = defaultdict(int)
        for estado, palabras in vivos.items():
            for hijo in hijos_directos(estado):
                if hijo[0] == 3:
                    exitos += palabras
                elif hijo == (0, 0):
                    muertos += palabras
                elif abs(hijo[1]) > radio:
                    exteriores += palabras
                else:
                    siguientes[hijo] += palabras
        vivos = siguientes
    total = 2**plazo
    assert exitos + muertos + exteriores + sum(vivos.values()) == total
    superior = total - muertos
    escala = 10**8
    return exitos * escala // total, (superior * escala + total - 1) // total


def comprobar(perfil, altura):
    escala, ocupacion, masa, recompensa, intervalos = ejecutar(perfil, altura)
    nivel_maximo = 12 if altura is None else altura - 1
    otro, otra_recompensa, otros_extremos = reconstruir(
        escala, ocupacion, nivel_maximo, altura, intervalos)
    assert all(otro.get(e, 0) == v for e, v in masa.items())
    assert all(masa.get(e, 0) == v for e, v in otro.items())
    assert (recompensa, intervalos) == (otra_recompensa, otros_extremos)
    print("reconstrucción por T(x), T(y), conservación y extremos: exacta")


if __name__ == "__main__":
    analizador = argparse.ArgumentParser(description=__doc__)
    analizador.add_argument("perfil", choices=("miniatura", "completo"))
    opciones = analizador.parse_args()
    for altura in (None, *range(3, 13)):
        comprobar(opciones.perfil, altura)
    if opciones.perfil == "completo":
        for signo in (1, -1):
            extremos = cotejar_altura_tres(signo, 512, 160)
            print("altura 3 por palabras, D inicial", signo, "sobre 100000000:", *extremos)
