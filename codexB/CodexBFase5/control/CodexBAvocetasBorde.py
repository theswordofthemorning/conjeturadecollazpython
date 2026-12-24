"""Regenerar y contrastar el certificado de crecimiento de R911.

Los enteros se reducen en orden decreciente de resto, con las nuevas
entradas disponibles en la misma vuelta. La segunda comprobación recorre
literalmente los 19683 levantamientos y no usa la función de descenso.
"""

from pathlib import Path
import re


MODULO = 3 ** 8
MAXIMO = 4095
FUENTE = Path(__file__).resolve().parents[1] / "cruces/CodexBAvocetasLosPesosDelBordeExterior.lean"


def lee():
    palabras = re.findall(r"0x[0-9a-f]+", FUENTE.read_text(encoding="utf8"))
    if len(palabras) != 27 or any(len(w) != 731 for w in palabras):
        raise ValueError("longitud de los bloques de 243 masas")
    return [(int(w, 16) >> (12 * i)) % 4096 for w in palabras for i in range(243)]


def genera():
    """Mayor tabla entera acotada que deja al menos una unidad de margen."""
    v = [MAXIMO if y % 3 else 0 for y in range(MODULO)]
    reglas = []
    for y in range(MODULO - 1, 0, -1):
        if y % 3 == 0:
            continue
        q = (2 * y - 1) // 3
        reglas.append((y, 2 * y % MODULO, q if y % 3 == 2 else -1))
    vueltas = 0
    while True:
        cambio = False
        for y, par, hijo in reglas:
            disponible = 57434 * v[par]
            if hijo >= 0:
                r = hijo % (MODULO // 3)
                disponible += 138316 * min(v[r], v[r + 2187], v[r + 4374])
            nuevo = (disponible - 1) // 100000
            if nuevo < 0:
                raise ValueError(("agotado", y))
            if nuevo < v[y]:
                v[y] = nuevo
                cambio = True
        if not cambio:
            return v, vueltas
        vueltas += 1


def atajo(n):
    return (3 * n + 1) // 2 if n % 2 else n // 2


def comprueba(v):
    def g(n):
        return v[n % MODULO]

    if not (57434 ** 5 * 2 ** 4 <= 100000 ** 5 and
            138316 ** 5 * 2 ** 4 <= 100000 ** 5 * 3 ** 4):
        raise ValueError("coeficientes")
    margen = []
    for x in range(3 * MODULO):
        if x % 3 == 0:
            if g(x) != 0:
                raise ValueError(("múltiplo de tres", x))
            continue
        saldo = 57434 * g(2 * x) - 100000 * g(x)
        if atajo(2 * x) != x:
            raise ValueError(x)
        impar, resto = divmod(2 * x - 1, 3)
        if resto == 0:
            if impar % 2 != 1 or atajo(impar) != x:
                raise ValueError((x, impar))
            saldo += 138316 * g(impar)
        if saldo < 1:
            raise ValueError(("insuficiente", x, saldo))
        margen.append(saldo)
    print("módulo", MODULO, "levantamientos", 3 * MODULO, "unidades", len(margen))
    print("mínimo en unidades", min(g(x) for x in range(MODULO) if x % 3),
          "máximo", max(v), "menor excedente", min(margen))
    print("márgenes enteros de las potencias")
    print(100000 ** 5 - 57434 ** 5 * 2 ** 4, 100000 ** 5 * 3 ** 4 - 138316 ** 5 * 2 ** 4)


def main():
    tabla = lee()
    generada, vueltas = genera()
    if tabla != generada:
        raise ValueError("diferencia con las masas incluidas en Lean")
    print("R911. Coincidencia tras", vueltas, "vueltas con descenso en orden inverso.")
    comprueba(tabla)


if __name__ == "__main__":
    main()
