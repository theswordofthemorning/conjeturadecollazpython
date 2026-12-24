"""Genera y comprueba el certificado de R848 para la cota de R851.

Ejecutar con Python 3. Sólo se usan enteros y la biblioteca estándar.
El estado s sube a s+1 al anteponer un par, baja a s-3 al anteponer
un impar y recibe cero fuera de 0..63. Las tres posibles extensiones
del residuo del padre se examinan antes de dividir entre tres.
"""

import argparse
from pathlib import Path


RAIZ = Path(__file__).resolve().parents[1]
ARCHIVO = RAIZ / "cruces" / "CodexBAvocetasPesosEnUnaBandaDeSesentaYCuatro.lean"
RESTOS = 243
ANCHO = 64
TOPE = 4095


def generar():
    """Máximo punto fijo bajo el tope, por iteración entera descendente."""
    pares = []
    bifurcaciones = []
    actual = [0] * (ANCHO * RESTOS + 1)
    for s in range(ANCHO):
        for y in range(RESTOS):
            if y % 3 == 0:
                continue
            i = s * RESTOS + y
            actual[i] = TOPE
            # La última celda queda a cero, también para el borde alto.
            par = (s + 1) * RESTOS + 2 * y % RESTOS if s + 1 < ANCHO else -1
            if y % 3 != 2 or s < 3:
                pares.append((i, par))
            else:
                impares = [
                    (s - 3) * RESTOS + ((2 * (y + j * RESTOS) - 1) // 3) % RESTOS
                    for j in range(3)
                ]
                bifurcaciones.append((i, par, *impares))
    vueltas = 0
    while True:
        nueva = actual.copy()
        for i, par in pares:
            cota = 25 * actual[par] // 33
            if cota < actual[i]:
                nueva[i] = cota
        for i, par, a, b, c in bifurcaciones:
            cota = 25 * (actual[par] + min(actual[a], actual[b], actual[c])) // 33
            if cota < actual[i]:
                nueva[i] = cota
        if nueva == actual:
            break
        vueltas += 1
        actual = nueva
    tabla = [actual[i * RESTOS:(i + 1) * RESTOS] for i in range(ANCHO)]
    return tabla, vueltas


def empaqueta(tabla):
    return "\n".join(
        "    0x" + "".join(f"{fila[y]:03x}" for fila in reversed(tabla))
        + ("," if y < 242 else "") if y % 3 else "    0,"
        for y in range(RESTOS)
    )


def lee():
    texto = ARCHIVO.read_text(encoding="utf-8")
    cuerpo = texto.split("def paquetes : List ℕ :=\n  [\n", 1)[1].split("]", 1)[0]
    return cuerpo, [int(token, 0) for token in cuerpo.split(",")]


def verifica(paquetes):
    """Cotejo por levantamiento directo, independiente de la iteración."""
    assert len(paquetes) == 243
    assert all(0 <= x < 4096 ** 64 for x in paquetes)

    def valor(s, y):
        if 0 <= s < 64:
            return paquetes[y % 243] // (4096 ** s) % 4096
        return 0

    ajustadas = 0
    positivas = 0
    for y in range(729):
        for s in range(64):
            p = valor(s, y)
            if y % 3 == 0:
                assert p == 0
            z, resto = divmod(2 * y - 1, 3)
            apoyo = valor(s + 1, 2 * y)
            if resto == 0:
                assert z % 2 == 1 and (3 * z + 1) // 2 == y
                apoyo += valor(s - 3, z)
            assert 33 * p <= 25 * apoyo, (s, y, p, apoyo)
            positivas += int(p > 0)
            ajustadas += int(p > 0 and 33 * p == 25 * apoyo)
    piso = min(valor(16, y) for y in range(243) if y % 3)
    assert 3 * piso >= 4095 and 33 ** 5 > 4 * 25 ** 5
    return piso, positivas, ajustadas


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emitir", action="store_true", help="imprime las filas de Lean")
    parser.add_argument("--solo-cotejo", action="store_true", help="omite la regeneración")
    opciones = parser.parse_args()
    if opciones.emitir:
        print(empaqueta(generar()[0]))
        return
    texto, paquetes = lee()
    if not opciones.solo_cotejo:
        tabla, vueltas = generar()
        assert texto == empaqueta(tabla)
        print(f"Tabla regenerada idéntica tras {vueltas} descensos estrictos.")
    piso, positivas, ajustadas = verifica(paquetes)
    print("T(x) = x/2 si x es par, (3x+1)/2 si es impar. Se continúa tras 1.")
    print("R848, 243 filas de 64 estados. Se cotejan los tres levantamientos por fila.")
    print(f"46656 transiciones válidas, {positivas} con peso positivo, {ajustadas} de esas con igualdad.")
    print(f"Mínimo en estado 16 sobre unidades = {piso}. Máximo admisible = 4095.")
    print(f"33^5 - 4*25^5 = {33 ** 5 - 4 * 25 ** 5}.")


if __name__ == "__main__":
    main()
