"""Orden, poda y empates en todos los árboles con raíz P<=N.

Se construyen por dos métodos. De cada y salen todos sus récords
físicos. De cada P se reconstruyen sus entradas inversas. Solo se
usan enteros positivos y el atajo de Collatz T. El reloj parte de 0.
"""
import argparse
from collections import defaultdict
import csv
from fractions import Fraction
import sys


def adelante(n):
    por_raiz = [[] for _ in range(n + 1)]
    for inicio in range(1, n + 1):
        vistos = set()
        y = inicio
        techo = j = w = 0
        mayor_num, mayor_den = 0, 1
        num, den = 1, 1
        while y <= n and y not in vistos:
            vistos.add(y)
            nuevo = num * mayor_den > mayor_num * den
            if nuevo:
                mayor_num, mayor_den = num, den
            if y > techo:
                techo = y
                por_raiz[y].append((inicio, j, w, nuevo))
            j += 1
            den *= 2
            if y % 2:
                y = (3 * y + 1) // 2
                w += 1
                num *= 3
            else:
                y //= 2
    return por_raiz


def inversas(p):
    entradas = [(p, 0, 0, True)]
    for z, i, w, vive in entradas:
        if 2 * z < p:
            entradas.append((2 * z, i + 1, w, vive and 2**(i + 1) < 3**w))
        if z % 3 == 2:
            entradas.append(((2 * z - 1) // 3, i + 1, w + 1, vive and 2**(i + 1) < 3**(w + 1)))
    return sorted(entradas)


def lee(entradas):
    grupos = defaultdict(lambda: [[], []])
    anterior = None
    inversion = None
    fisico = entradas[0][0]
    precio = None
    fuera = 0
    maximo = None
    for z, j, w, vive in entradas:
        grupos[j, w][vive].append(z)
        razon = Fraction(2**j, 3**w)
        if z % 6 == 2 and (maximo is None or razon > maximo[0]):
            maximo = (razon, z)
        if not vive:
            fuera += 1
        elif precio is None or razon < precio[0]:
            precio = (razon, z)
        if anterior is not None and razon < anterior[0] and inversion is None:
            inversion = (anterior[1], z)
        anterior = (razon, z)
    pares = [(q[0], r[0], j, w) for (j, w), (q, r) in grupos.items() if q and r]
    if not inversion and (fuera or precio[1] != fisico):
        raise ValueError("Árbol fiel con pérdida o relevo")
    return inversion, fuera, pares, fisico, precio[1], maximo


def resumen(n, muestras):
    tabla = adelante(n)
    cortes = {2**i for i in range(n.bit_length())}
    nuevas = set()
    total = [0] * 7
    salida = csv.writer(sys.stdout, lineterminator="\n")
    salida.writerow(["P", "entradas", "fisico", "precio", "inversion_a", "inversion_b",
                     "perdidas", "grupos_dobles", "ausente", "conservado", "fecha", "peso",
                     "cima_extrema", "inverso_maximo", "acum_V", "acum_inversion", "acum_perdida",
                     "acum_doble", "acum_relevo", "acum_solo_orden", "acum_perdida_sin_relevo"])
    for p in range(1, n + 1):
        entradas = inversas(p)
        if entradas != tabla[p]:
            raise ValueError(f"Desacuerdo entre los dos métodos en P={p}")
        inv, fuera, pares, fisico, precio, maximo = lee(entradas)
        marcas = (p % 3 == 2, bool(inv), fuera > 0, bool(pares), fisico != precio,
                  bool(inv) and fuera == 0, fuera > 0 and fisico == precio)
        for i, presente in enumerate(marcas):
            if presente:
                total[i] += 1
                if total[i] == 1:
                    nuevas.add(p)
        if p in cortes or p == n or p in muestras or p in nuevas or inv:
            salida.writerow([p, len(entradas), fisico, precio, *(inv or ("", "")),
                             fuera, len(pares), *(min(pares) if pares else ("",) * 4),
                             *(maximo[::-1] if maximo else ("", "")), *total])


def caminos():
    salida = csv.writer(sys.stdout, lineterminator="\n")
    salida.writerow(["origen", "i", "sitio", "w", "precio", "record_fisico", "record_precio"])
    for a in [257, 258, 171]:
        x, w, marca, precio = a, 0, 0, Fraction(0)
        for i in range(30):
            v = Fraction(3**w, 2**i)
            salida.writerow([a, i, x, w, v, int(x > marca), int(v > precio)])
            if x == 395:
                break
            marca = max(marca, x)
            precio = max(precio, v)
            w += x % 2
            x = (3 * x + 1 if x % 2 else x) // 2
        else:
            raise ValueError("No se encontró 395")


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--limite", type=int, default=65536)
    p.add_argument("--caminos", action="store_true")
    p.add_argument("--muestras", type=int, nargs="+",
                   default=[1, 5, 62, 242, 350, 386, 395, 593, 890, 3644, 4616, 9232])
    args = p.parse_args()
    if args.limite < 1:
        p.error("La altura máxima debe ser positiva")
    if args.caminos:
        caminos()
    else:
        resumen(args.limite, set(args.muestras))


if __name__ == "__main__":
    principal()

