"""Control por conjuntos de las 16 rondas ampliadas de R1276–R1284.

Los argumentos se pasan por la línea de comandos. Se rehacen las máscaras
pequeñas con la inversión de R1159 y se comprueban las dos transferencias
en enteros en las alturas iniciales. No se evalúan órbitas hasta el uno.
"""

import argparse
from pathlib import Path
import runpy


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def registra(pasos, e, r):
    arcos = [(k, k+h, k+2*h, k+3*h)
             for h, m, restos in pasos for k in range(h) if (r+e*k) % m in restos]
    vistos = set(range(128))
    borde = 384 if e % 3 == 2 else 260
    faltan = {k for k in range(128, borde) if (r+e*k) % 3}
    for n in range(1, 17):
        nuevos = set()
        for a, b, c, z in arcos:
            if a in vistos and b in vistos:
                if c in vistos:
                    nuevos.add(z)
                if z in vistos:
                    nuevos.add(c)
        vistos.update(nuevos)
        faltan.difference_update(nuevos)
        if not faltan:
            return n
    raise ValueError((e, r, borde, sorted(faltan)))


def enteros(d, paso):
    D = 2**d
    par = D % 3 == 1
    limite = (8*D+2)//3 if par else (65*D+31)//32
    cambios, peor = 0, 0
    for x in range(2*D, limite):
        if x % 2 == 0:
            exige(0 < paso(x) < 2*D, d, x)
        elif par:
            i = paso(x) - 3*D
            exige(0 < i < D and (2*D+i) % 3 != 0, d, x, i)
            cambios += 1
        else:
            i = x - 2*D
            vueltas = 0
            while (2*D+i) % 3 == 0:
                j = (2*i-1)//3
                exige(0 < j < i and paso(2*D+j) == 3*D+i, d, x, j)
                i = j
                vueltas += 1
            exige(vueltas <= d and 32*i < D, d, x)
            cambios += vueltas > 0
            peor = max(peor, vueltas)
    print("altura", d, "D", D, "primero fuera", limite,
          "cambios", cambios, "máximo de vueltas inversas", peor)


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, required=True)
    a = p.parse_args()
    if not 8 <= a.hasta <= 24:
        p.error("Se comprueban los pisos de 8 a 24 como máximo.")
    original = runpy.run_path(str(Path(__file__).with_name("CodexBAvocetasUnaPareja.py")))
    pasos = original["tablas"](original["FUENTE"])
    for resto in (1, 2):
        rondas = [registra(pasos, e, r) for e in range(resto, 81, 3) for r in range(81)]
        print("E módulo 3", resto, "filas", len(rondas), "máximo de rondas", max(rondas))
    for d in range(8, a.hasta+1):
        enteros(d, original["atajo"])


if __name__ == "__main__":
    principal()
