"""Control directo de R1378–1386, independiente del programa en C++.

Atajo T sobre positivos. Avanza todas las trayectorias, aun las perdedoras.
Para cada destino compara los enteros 3^w 2^(K-k) y desempata por origen.
El resultado se puede cotejar exactamente con el CSV del otro cálculo.
"""

import argparse
import csv
import io
import sys
from pathlib import Path


def calcula(limite, pasos, adicional):
    extremo = limite + pasos // 3 + adicional
    pesos = [0] * (extremo + 1)
    salidas = list(range(extremo + 1))
    potencias = [3**j for j in range(pasos + 1)]
    base = 1 << pasos
    mejor = {n: (base, n, 0, 0) for n in range(1, extremo + 1)}
    primero = 1
    yield ("d", "cantidad", "minimo", "salida", "peso", "suma_indices",
           "xor_indices", "fecha_rival", "peso_rival")
    for d in range(1, pasos + 1):
        suben = []
        valores = [p << (pasos - d) for p in potencias[:d + 1]]
        for n in range(1, extremo + 1):
            y = salidas[n]
            if y % 2:
                pesos[n] += 1
                y += 2 * y + 1
            y //= 2
            salidas[n] = y
            w = pesos[n]
            valor = valores[w]
            anterior = mejor.get(y)
            if anterior is None or valor > anterior[0] or (
                    valor == anterior[0] and n < anterior[1]):
                mejor[y] = valor, n, d, w
                if n <= limite:
                    suben.append(n)
        indices = [n for n in suben if mejor[salidas[n]][1] == n]
        mezcla = 0
        for n in indices:
            mezcla ^= n
        minimo = indices[0] if indices else None
        fecha, impares = None, None
        if minimo != primero:
            fecha, impares = mejor[salidas[primero]][2:]
        salida = salidas[minimo] if minimo else None
        peso = pesos[minimo] if minimo else None
        yield (d, len(indices), minimo, salida, peso, sum(indices), mezcla,
               fecha, impares)
        if not indices:
            break
        primero = minimo


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limite", required=True, type=int)
    parser.add_argument("--pasos", required=True, type=int)
    parser.add_argument("--adicional", default=0, type=int)
    parser.add_argument("--cotejar", type=Path)
    argumentos = parser.parse_args()
    if min(argumentos.limite, argumentos.pasos) < 1 or argumentos.adicional < 0:
        parser.error("Límite y pasos positivos, adicional no negativo")
    texto = io.StringIO()
    csv.writer(texto, lineterminator="\n").writerows(calcula(
        argumentos.limite, argumentos.pasos, argumentos.adicional))
    datos = texto.getvalue()
    if argumentos.cotejar is None:
        sys.stdout.write(datos)
        return
    otro = argumentos.cotejar.read_text(encoding="utf-8")
    if otro != datos:
        for fila, (a, b) in enumerate(zip(datos.splitlines(), otro.splitlines()), 1):
            if a != b:
                raise ValueError((fila, a, b))
        raise ValueError(("longitudes", len(datos), len(otro)))
    print("Coinciden", len(datos.splitlines()) - 1, "pisos")


if __name__ == "__main__":
    main()
