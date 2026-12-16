"""Proyección exacta de ocho duraciones por peso y por tiempo acumulado."""
import argparse
from pathlib import Path


def pesos():
    tabla = {0: 0}
    for j in range(28, 401):
        p = 0
        while 3**(p+1) < 2**j:
            p += 1
        if 2**j < 2*3**p:
            tabla[j] = p
    return tabla


def generar(h):
    p = pesos()
    fechas = [j for j in p if j >= 6*h//5+4]
    niveles = [{0}]
    for _ in range(8):
        niveles.append({a+j for j in fechas for a in niveles[-1] if p.get(a+j) == p[a]+p[j]})
    for i in range(8):
        for a in sorted(niveles[i]):
            opciones = {}
            for j in fechas:
                if a+j not in niveles[i+1] or p[a+j] != p[a]+p[j]:
                    continue
                for u in niveles[7-i]:
                    if p.get(a+j+u) != p[a+j]+p[u]:
                        continue
                    # El enlace completo desde este índice hasta el último dura j+u.
                    # El redondeo inferior conserva también el caso de igualdad.
                    limite = (48898 << (h+j+u)) // (49152*3**(p[j]+p[u]))
                    opciones[j] = min(opciones.get(j, limite), limite)
            if opciones:
                yield i, a, max(2**h, min(opciones.values())), sorted(opciones)


def contraste(h, registrar=None):
    # Recorrer particiones sin ordenar las etapas. Después se elige cada submulticonjunto
    # inicial y cada valor posible del salto que lo sigue.
    margen = max(28, 6*h//5+4)
    tabla = {}
    for r in range(1, 253):
        j = (3**r).bit_length()
        if margen <= j <= 400:
            tabla[j] = r

    def descomponer(lista, total, peso):
        if len(lista) == 8:
            yield lista
            return
        for j, r in tabla.items():
            if lista and j < lista[-1]:
                continue
            if total+j*(8-len(lista)) > 400:
                return
            if 2*3**(peso+r) > 2**(total+j):
                yield from descomponer(lista+[j], total+j, peso+r)

    estados = {}
    cantidad = 0
    for lista in descomponer([], 0, 0):
        cantidad += 1
        if registrar is not None:
            registrar(lista)
        parciales = {(0, 0, 0)}
        for j in lista:
            parciales |= {(i+1, a+j, b+tabla[j]) for i, a, b in parciales}
        total = sum(lista)
        peso = sum(tabla[j] for j in lista)
        for i, a, b in parciales:
            if i == 8:
                continue
            minimo = max(2**h, 48898 * 2**(h+total-a) // (49152*3**(peso-b)))
            if (i, a) not in estados:
                estados[i, a] = [minimo, set()]
            estados[i, a][0] = min(estados[i, a][0], minimo)
        for j in set(lista):
            resto = lista.copy()
            resto.remove(j)
            prefijos = {(0, 0)}
            for valor in resto:
                prefijos |= {(i+1, a+valor) for i, a in prefijos}
            for i, a in prefijos:
                estados[i, a][1].add(j)
    return cantidad, [(i, a, m, sorted(f)) for (i, a), (m, f) in sorted(estados.items())]


def guardar(h, carpeta):
    filas = list(generar(h))
    cantidad, otras = contraste(h)
    if filas != otras:
        raise ValueError((h, "planes incompatibles"))
    with (carpeta / f"plan{h}.txt").open("w", encoding="ascii") as salida:
        for i, a, minimo, opciones in filas:
            print(i, a, minimo, len(opciones), *opciones, file=salida)
    print(h, 6*h//5+4, cantidad, len(filas), filas[0][2], len(filas[0][3]), flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("desde", type=int)
    parser.add_argument("hasta", type=int)
    parser.add_argument("carpeta", type=Path)
    args = parser.parse_args()
    if not 20 <= args.desde <= args.hasta <= 35:
        parser.error("se requiere 20 ≤ desde ≤ hasta ≤ 35")
    for altura in range(args.desde, args.hasta+1):
        guardar(altura, args.carpeta)
