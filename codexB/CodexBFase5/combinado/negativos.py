"""Casillas inmediatamente anteriores a la frontera de bits y tritos.

Se usa el mismo objetivo J para el reloj K=J+299 y el corte de centros.
Se buscan miembros de la casilla sin visita a ese destino. El resultado
se verifica por longitud en contraste_frontera.py.
"""

import argparse
import gzip
import json
from pathlib import Path
import runpy

MOTOR = runpy.run_path(str(Path(__file__).with_name("destino.py")))
T = MOTOR["T"]
U = 189


def solicitar(modo, x, c, fronteras):
    if modo == "fijo":
        if not c:
            yield 389, U-2, 0
        elif MOTOR["nivel"](c) > 0:
            yield 389, MOTOR["nivel"](c)-1, 1
        return
    anterior = None
    for t in fronteras:
        D = max(16, t[0])
        if anterior is None:
            if D > 16:
                yield D-1, U-2, 0
        else:
            yield D-1, MOTOR["nivel"](anterior)-1, 1
        anterior = t


def visita(x, J, K, tabla):
    z = x
    for _ in range(J):
        z = T(z)
        if z < x:
            raise ValueError(("bajada", x, J))
    for l, p, a, b in MOTOR["intervalo"](x, z, K):
        for y in MOTOR["elegibles"](x, l, a, b, tabla[1]):
            if MOTOR["llega"](y, l, p, x, z, tabla[0]):
                return y, l, p
    return None


def buscar(x, J, b, desde, tabla, maximo):
    if J < 16 or not 0 <= b <= U-2 or x <= MOTOR["borde"](J+299):
        raise ValueError(("parámetros", x, J, b))
    A = 2**J*3**(b+2)
    anteriores = []
    for t in range(desde, maximo+1):
        if t > 0 and t%3 == 0:
            continue
        n = x+t*A
        v = visita(n, J, J+299, tabla)
        if v is None:
            return n, t, anteriores
        y, k, p = v
        anteriores.append((t, str(y), k, p))
    raise ValueError(("sin testigo", x, J, b, maximo))


def generar(fuente, destino, modo, maximo):
    tabla = MOTOR["tabla"]()
    mayores, total, movidos = 0, 0, 0
    with gzip.open(fuente, "rt", encoding="utf-8") as f, destino.open("x", encoding="utf-8") as salida:
        for linea in f:
            r, x, es, mejor, tritos, fronteras = json.loads(linea)
            for J, b, desde in solicitar(modo, x, mejor, fronteras):
                n, a, ensayos = buscar(x, J, b, desde, tabla, maximo)
                mayores = max(mayores, a)
                total += 1
                movidos += int(a > 0)
                fila = [r, str(n), J, b, a, ensayos]
                salida.write(json.dumps(fila, separators=(",", ":"))+"\n")
                if total%500 == 0:
                    print("Filas", total, "máximo índice", mayores, flush=True)
    print("Total", total, "movidas", movidos, "máximo índice", mayores)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--fuente", type=Path, required=True)
    p.add_argument("--destino", type=Path, required=True)
    p.add_argument("--modo", choices=["fijo", "frontera"], required=True)
    p.add_argument("--maximo", type=int, required=True)
    args = p.parse_args()
    generar(args.fuente, args.destino, args.modo, args.maximo)
