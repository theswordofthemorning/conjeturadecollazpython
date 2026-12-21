"""Seleccionar estados por cuántas palabras cubiertas pasan por cada uno."""
from argparse import ArgumentParser
from collections import Counter
from functools import lru_cache
from pathlib import Path
import re


def minimo(j):
    return 4961*j//7863 + 1


def criba(k, f, bit):
    w, r, pide = f
    exige = pide or w <= minimo(k)
    if bit == 0 and (w < minimo(k+1) or (r == 1 and exige)):
        return None
    return w+bit, 2 if bit else 3-r, exige and r == 2


def vecino(a, d, bit):
    otro = (bit+d) % 2
    z = a + otro - bit
    numerador = 3**(bit + max(z, 0) - max(a, 0))*d
    numerador += 3**max(-z, 0)*otro - 3**max(z, 0)*bit
    assert numerador % 2 == 0
    return z, numerador // 2


def buscar(op, cola):
    capas = [{(-1, -2, (16, 2, False)): 1}]
    # Se conservan sólo los pares que permanecen dentro de la caja.
    for k in range(16, op.corte):
        nueva = Counter()
        for (a, d, f), n in capas[-1].items():
            for bit in (0, 1):
                g = criba(k, f, bit)
                if g is None:
                    continue
                z, b = vecino(a, d, bit)
                if (z or b) and abs(z) <= op.potencia and abs(b) <= op.distancia:
                    nueva[z, b, g] += n
        capas.append(nueva)

    # Para cada visita se multiplican prefijos por terminaciones con reunión.
    puntos = Counter()
    antes = {}
    for k in range(op.corte-1, 15, -1):
        nueva = {}
        for (a, d, f), n in capas[k-16].items():
            exitos = 0
            for bit in (0, 1):
                g = criba(k, f, bit)
                if g is None:
                    continue
                z, b = vecino(a, d, bit)
                if z == b == 0:
                    exitos += cola(k+1, g)
                else:
                    exitos += antes.get((z, b, g), 0)
            if exitos:
                nueva[a, d, f] = exitos
                puntos[a, d] += n*exitos
        antes = nueva
    # Desempate por el primer encuentro en el recorrido anterior.
    elegidos = [p for p, _ in puntos.most_common(op.estados)]
    assert len(elegidos) == op.estados and elegidos[0] == (-1, -2)
    return elegidos


def construir(elegidos, ruta):
    indices = {p: j for j, p in enumerate(elegidos, 2)}
    indices[0, 0] = 1
    filas = [(1, 1, 0, 0, 0), (1, 1, 0, 1, 1)]
    for a, d in elegidos:
        hijos = tuple(indices.get(vecino(a, d, i), 0) for i in (0, 1))
        filas.append((3**max(a, 0), 3**max(-a, 0), d, *hijos))
    texto = ruta.read_text(encoding="utf-8").split("def datos : List Dato := [")[1].split("]")[0]
    escritas = [tuple(map(int, m.split(","))) for m in re.findall("⟨([^⟩]+)⟩", texto)]
    assert filas == escritas
    return filas


def main():
    parser = ArgumentParser(description=__doc__)
    for nombre in ("fecha", "corte", "estados", "potencia", "distancia"):
        parser.add_argument("--"+nombre, type=int, required=True)
    parser.add_argument("--tabla", required=True, type=Path)
    op = parser.parse_args()
    if not (16 < op.corte <= op.fecha < 470 and min(op.potencia, op.distancia, op.estados) > 0):
        parser.error("Revisar el corte, la fecha y los límites de los estados.")

    @lru_cache(None)
    def cola(k, f):
        if k == op.fecha:
            return 1
        total = 0
        for bit in (0, 1):
            g = criba(k, f, bit)
            if g is not None:
                total += cola(k+1, g)
        return total

    filas = construir(buscar(op, cola), op.tabla)

    @lru_cache(None)
    def contar(k, f, i):
        if i == 1:
            return 0
        if i == 0 or k >= op.corte:
            return cola(k, f)
        total = 0
        for bit in (0, 1):
            g = criba(k, f, bit)
            if g is not None:
                total += contar(k+1, g, filas[i][3+bit])
        return total

    print("peso16,resto3,con_signo,con_vecino,ganadas,total")
    for w in range(17):
        for r in (1, 2):
            f = w, r, False
            antes = cola(16, f)
            quedan = contar(16, f, 2 if w == 16 else 0)
            print(w, r, antes, quedan, antes-quedan, 2**(op.fecha-16), sep=",")


if __name__ == "__main__":
    main()
