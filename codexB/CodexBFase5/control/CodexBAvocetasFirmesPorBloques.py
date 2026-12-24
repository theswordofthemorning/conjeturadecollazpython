"""Prepara los umbrales y coteja las dos lecturas del mapa de firmeza.

El primer programa ensaya todos los restos viables de la salida intermedia.
El segundo usa un saldo entero y ensaya todas las entradas del bloque alto.
Ambos reciben la altura binaria D y el número de bloques adicionales.
"""

import argparse
import csv
import sys
from pathlib import Path


def exige(prueba, *datos):
    if not prueba:
        raise ValueError(datos)


def umbrales(K):
    r = 0
    for d in range(K + 1):
        if 3**r < 2**d:
            r += 1
        exige(2**d <= 3**r < 3 * 2**d, "umbral", d)
        exige((665 * d + 1053) // 1054 == r, "saldo", d, r)
        yield r


def total(bits):
    """Cuenta palabras firmes por longitud y peso, sin recorrer los índices."""
    tabla = {0: 1}
    for d, r in enumerate(umbrales(bits)):
        if d:
            tabla = {w: tabla.get(w - 1, 0) + tabla.get(w, 0)
                     for w in range(r, d + 1)}
    return sum(tabla.values())


def firme(n, altura):
    w = 0
    for j in range(1, altura + 1):
        w += n % 2
        n = (3 * n + 1 if n % 2 else n) // 2
        if 3**w < 2**j:
            return False
    return True


def leer(archivo, bits, ancho, bloques):
    filas = []
    with archivo.open(encoding="utf-8") as f:
        for e, a in enumerate(csv.DictReader(f)):
            d = int(a["altura"])
            c = int(a["firmes"])
            n = int(a["primero"] or 0)
            exige(e <= bloques and int(a["bits"]) == bits and d == bits + ancho * e,
                  "altura", archivo, e)
            exige(0 <= c <= 2**bits and 0 <= n < 2**bits and bool(c) == bool(n),
                  "cantidad", archivo, e)
            if filas:
                previo, ultimo = filas[-1]
                exige(previo > 0 and c <= previo and (not c or n >= ultimo),
                      "orden", archivo, e)
            filas.append((c, n))
    exige(filas and (len(filas) == bloques + 1 or filas[-1][0] == 0),
          "incompleto", archivo)
    return filas


def combina(carpeta, partes, bits, ancho, bloques):
    recuentos = [leer(carpeta / f"{i}.csv", bits, ancho, bloques) for i in range(partes)]
    lista = []
    for e in range(max(map(len, recuentos))):
        activos = [v[e] for v in recuentos if len(v) > e and v[e][0]]
        cantidad = sum(c for c, n in activos)
        m = min((n for c, n in activos), default=0)
        d = bits + ancho * e
        if m:
            exige(firme(m, d), "mínimo sin firmeza", m, d)
        lista.append((bits, d, cantidad, m or ""))
    exige(lista[0][2] == total(bits), "prefijos", bits)
    return lista


def principal():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--bits", type=int, required=True)
    p.add_argument("--bloques", type=int, required=True)
    p.add_argument("--ancho", type=int, default=12)
    p.add_argument("--umbrales", action="store_true")
    p.add_argument("--partes", type=int, default=1)
    p.add_argument("--carpeta", type=Path)
    p.add_argument("--contraste", type=Path)
    a = p.parse_args()
    exige(1 <= a.bits <= 46 and 1 <= a.bloques <= 160 and 4 <= a.ancho <= 16,
          "límites")
    lista = list(umbrales(a.bits + a.ancho * a.bloques))
    if a.umbrales:
        print(*lista, sep="\n")
        return
    exige(a.carpeta is not None and 0 < a.partes <= 1024, "faltan partes")
    filas = combina(a.carpeta, a.partes, a.bits, a.ancho, a.bloques)
    if a.contraste:
        exige(filas == combina(a.contraste, a.partes, a.bits, a.ancho, a.bloques),
              "no coinciden los dos métodos")
    w = csv.writer(sys.stdout, lineterminator="\n")
    w.writerow(["bits", "altura", "firmes", "primero"])
    w.writerows(filas)


if __name__ == "__main__":
    principal()
