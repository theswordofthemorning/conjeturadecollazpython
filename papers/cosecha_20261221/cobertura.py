"""Verifica el certificado positivo del Victus usando sólo enteros de Python.

Ejecutar con python3 -B cobertura.py. Las parejas son las de Codex B, en
el orden de los módulos CodexBArcos17.lean y CodexBArcos18.lean.
"""

import csv
from pathlib import Path


def verificar(k, pasos, archivo):
    modulo = 3 ** (k + 2)
    periodo = 2 * 3 ** (k + 1)
    inicio = 0
    total = 0
    with archivo.open(encoding="ascii", newline="") as datos:
        filas = csv.reader(datos)
        if next(filas, None) != ["i", "j"]:
            raise ValueError(f"Cabecera inesperada en {archivo}")
        for total, (primera, segunda) in enumerate(filas, 1):
            i, j = int(primera), int(segunda)
            if not 0 <= i < j < pasos:
                raise ValueError(f"Posiciones inválidas en el par {total}")
            correccion = (3 * pow(2, i, modulo) + pow(2, j, modulo)) % modulo
            if correccion != pow(2, inicio, modulo):
                raise ValueError(f"Falla el par {total} en el exponente {inicio}")
            # Trasladar i y j a la vez multiplica la corrección por dos.
            inicio += pasos - j
    if inicio < periodo:
        raise ValueError(f"Faltan {periodo - inicio} exponentes del ciclo")
    return total, inicio, periodo


if __name__ == "__main__":
    for precision, plazo in ((17, 238_897), (18, 238_961)):
        ruta = Path(__file__).with_name(f"arcos{precision}.csv")
        pares, fin, periodo = verificar(precision, plazo, ruta)
        print(f"k={precision} D={plazo} pares={pares} [0,{fin}) periodo={periodo}")
