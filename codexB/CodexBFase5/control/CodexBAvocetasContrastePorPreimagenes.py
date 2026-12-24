"""Enumera por preimágenes naturales y coteja todas las fichas de un CSV."""

import argparse
import csv
from fractions import Fraction
from pathlib import Path


def perfiles(pasos):
    # Los cortes donde cambia algún peso son potencias de 2 divididas
    # por la mayor potencia de 3 que no las supera.
    fases = [Fraction(1)]
    peso = [0]
    for i in range(1, pasos+1):
        a = peso[-1]+int(3**(peso[-1]+1) <= 2**i)
        peso.append(a)
        fases.append(Fraction(2**i, 3**a))
    limites = sorted({v for v in fases if v < 2} | {Fraction(2)})
    datos = {}
    for izq, der in zip(limites, limites[1:]):
        z = visita = 0
        cuenta = 0
        for i in range(1, pasos+1):
            nueva = peso[i]+int(izq < fases[i])
            if visita % 2 != nueva-cuenta:
                visita += 3**cuenta
                z += 2**(i-1)
            visita = (3*visita+1)//2 if visita % 2 else visita//2
            cuenta = nueva
            clave = (i, z)
            if clave in datos:
                ini, fin, x, a = datos[clave]
                if (fin, x, a) != (izq, visita, cuenta):
                    raise ArithmeticError(("intervalos", clave))
                datos[clave] = (ini, der, visita, cuenta)
            else:
                datos[clave] = (izq, der, visita, cuenta)
    return datos


def preimagenes(e, r, z, visita, peso):
    # La visita final está fijada. El rival tiene exactamente
    # 'necesita' pasos impares, y los demás son pares.
    necesita = peso-e-1
    if necesita < 0:
        return
    valores, pesos = [z], [0]
    for _ in range(r):
        x = valores[-1]
        valores.append((3*x+1)//2 if x % 2 else x//2)
        pesos.append(pesos[-1]+x % 2)
    if (valores[-1], pesos[-1]) != (visita, peso):
        raise ArithmeticError(("guía", r, z))
    pila = [(r, visita, necesita)]
    while pila:
        i, y, impares = pila.pop()
        if i == 0:
            if impares == 0 and y % 2 == 0:
                d = y-3**(e+1)*z
                if 3**(e+1) <= 2*d+1 and 4*d+1 < (2*r+1)*3**(e+1):
                    yield d
            continue
        if not 1 <= pesos[i]-impares <= e+1:
            continue
        if impares > 0 and y % 3 == 0:
            continue
        if impares < i and 2*y != valores[i-1]:
            pila.append((i-1, 2*y, impares))
        if impares and y % 3 == 2 and (2*y-1)//3 != valores[i-1]:
            pila.append((i-1, (2*y-1)//3, impares-1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--excesos", nargs="+", type=int, required=True)
    parser.add_argument("--pasos", type=int, required=True)
    parser.add_argument("--lista", type=Path, required=True)
    args = parser.parse_args()
    if min(args.excesos) < 0 or args.pasos < 1:
        parser.error("Se necesita exceso no negativo y plazo positivo")
    with args.lista.open(encoding="utf-8", newline="") as archivo:
        lector = csv.reader(archivo)
        encabezado = next(lector)
        if encabezado != ["exceso", "largo", "resto", "desplazamiento", "incluido", "excluido"]:
            raise ValueError(encabezado)
        faltan = set()
        for e, r, z, d, a, b in lector:
            fila = int(e), int(r), int(z), int(d), Fraction(a), Fraction(b)
            if fila in faltan:
                raise ArithmeticError(("repetida", fila))
            faltan.add(fila)
    datos = perfiles(args.pasos)
    print("Perfiles de guía", len(datos))
    for e in sorted(set(args.excesos)):
        suma = descartadas = 0
        for (r, z), (a, b, visita, peso) in datos.items():
            for d in preimagenes(e, r, z, visita, peso):
                faltan.remove((e, r, z, d, a, b))
                suma += 1
                descartadas += int(d % 3 == 0)
        print("Exceso", e, "fichas", suma, "múltiplos de tres", descartadas)
    if faltan:
        raise ArithmeticError(("sin cotejar", len(faltan), min(faltan)))
    print("Coincidencia completa")


if __name__ == "__main__":
    main()
