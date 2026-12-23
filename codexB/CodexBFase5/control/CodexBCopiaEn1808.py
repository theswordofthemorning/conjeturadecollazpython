"""Codex B · Copias en 1808 fechas a peso 20 o destinos en 1809.

Por defecto se toma w=27 y se verifican 6800 orígenes de T(w).
--destino z permite pedir cualquier unidad módulo 3 en la fecha 1809.
--residuo a, incluso fuera de W, pide una sola fila y muestra su origen.
--tabla produce todas las filas CSV en lugar del resumen.
"""
import argparse
from collections import Counter
import csv
from hashlib import sha256
from pathlib import Path
import runpy
import sys

ANT = runpy.run_path(str(Path(__file__).with_name("CodexBCopiasEn6800.py")))
W, T, P, M, C, semillas = (ANT[k] for k in ("W", "T", "P", "M", "C", "semillas"))
traza = ANT["traza"]
assert __debug__ and C == 3**21


def palabra(U, L, delta, reserva):
    # Una sola tabla común. reserva posiciones iniciales están ocupadas.
    inv, previos = semillas(L)
    for tope in range(L-1-delta, reserva+2, -2):
        for d in range(tope-reserva, 2, -1):
            par = previos.get((U-9*inv[d]) % C)
            if par is not None:
                b, a = divmod(par, L)
                if b < d:
                    return tope-d, tope-b, tope-a, tope
        U = (4*U+1) % C
    return None


def construye(a, z, L):
    A, p = traza(a, 16)
    m = 16-p
    delta = int(z % 3 == 1)
    for j in range(2 if m else 1):
        base = 3**(m+4)*A + 81*(3**m-2**m)*(1 << j)
        Y = (z << L)-base
        v = Y*pow(2, 1+delta-L, 3*C) % (3*C)
        assert v % 3 == 1
        cola = palabra((v-1)//3, L, delta, m+j)
        if cola is not None:
            break
    if cola is None:
        raise ArithmeticError((a, z, L, "las dos posiciones fallaron"))
    i, b, c, e = cola
    B = (27 << i)+(9 << b)+(3 << c)+(1 << e)
    n, resto = divmod(Y-B, 3*C)
    x = P(a, n)
    assert n >= 0 and resto == 0 and x > 0 and x % M == a
    # Se recalcula por la definición de T, sin reutilizar la congruencia.
    t, w = traza(x, 16)
    assert w == p and t == A+3**(p+2)*n
    impares = []
    for f in range(L):
        if t % 2:
            impares.append(f)
        t = T(t)
    assert t == z and w+len(impares) == 20
    assert tuple(impares) == tuple(range(j, j+m))+cola
    return a, p, m, j, i, b, c, e, n, x


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    tipo = parser.add_mutually_exclusive_group()
    tipo.add_argument("--viajero", type=int)
    tipo.add_argument("--destino", type=int)
    parser.add_argument("--residuo", type=int)
    parser.add_argument("--tabla", action="store_true")
    args = parser.parse_args()
    if args.destino is not None:
        z, L = args.destino, 1793
        if z <= 0 or z % 3 == 0:
            parser.error("El destino debe ser positivo y ajeno a los múltiplos de 3")
    else:
        w = 27 if args.viajero is None else args.viajero
        if w <= 0 or w % M not in W:
            parser.error("El viajero debe estar en la raíz")
        z, L = T(w), 1792
    if args.residuo is not None and not 0 <= args.residuo < M:
        parser.error("El residuo debe estar entre 0 y 589823")
    etiquetas = sorted(W) if args.residuo is None else [args.residuo]
    huella = sha256()
    writer = csv.writer(sys.stdout, lineterminator="\n")
    if args.tabla:
        writer.writerow(("residuo", "p", "m", "j", "i", "b", "c", "e", "n", "x"))
    menor = mayor = None
    uso = Counter()
    for a in etiquetas:
        fila = construye(a, z, L)
        uso[fila[3]] += 1
        if menor is None or fila[-1] < menor[-1]:
            menor = fila
        if mayor is None or fila[-1] > mayor[-1]:
            mayor = fila
        huella.update((",".join(map(str, fila))+"\n").encode("ascii"))
        if args.tabla:
            writer.writerow(fila)
    if not args.tabla:
        print("Destino", z, "fecha", 16+L, "peso", 20)
        print("Residuos verificados", len(etiquetas), "uso de cada prefijo", sorted(uso.items()))
        print("SHA-256 de las filas CSV sin cabecera", huella.hexdigest())
        print("Menor, residuo p m j i b c e", *menor[:-2])
        print("Mayor, residuo p m j i b c e", *mayor[:-2])
        print("Bits de los extremos", menor[-1].bit_length(), mayor[-1].bit_length())
        if args.residuo is not None:
            print("Índice", menor[-2])
            print("Valor", menor[-1])


if __name__ == "__main__":
    main()
