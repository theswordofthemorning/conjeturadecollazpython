"""R94. Segundo recuento por palabras de paridad y coordenadas del índice.
No usa los sufijos ni los sellos de la primera implementación para calcular.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from pathlib import Path
import runpy

C = Path(__file__).resolve().parent
R = runpy.run_path(str(C/"CodexBRecuentoDoble.py"))
G = R["G"]
P = R["P"]
CLASES = (0, 1, 3, 6, 7)
TOTAL = 2**27
PLAZAS = Counter(r % 9 for r in G)


def paridades(p):
    # Módulo 27, la división por dos multiplica por 14. Los
    # tres impares finales borran la semilla. Si sólo hay dos,
    # hace falta el resto 2 de la posición 16 módulo tres.
    filas = Counter()
    for palabra in range(2048):
        if palabra.bit_count()+p != 18:
            continue
        z, w = 2 if p == 16 else 0, p
        for i in range(11):
            bit = (palabra >> i) & 1
            z = (14*((3*z+1) if bit else z)) % 27
            w += bit
            if 3**w <= 2**(17+i):
                break
        else:
            if z % 3 == 1 and z//3 in PLAZAS:
                filas[z//3] += 1
    return tuple(filas[i] for i in CLASES)


SALIDAS = {p: paridades(p) for p in range(11, 17)}
CUENTA = {p: sum(PLAZAS[i]*n for i, n in zip(CLASES, fila)) for p, fila in SALIDAS.items()}


@lru_cache(None)
def quedan(i, mask):
    # Se mide el complemento de dos uniones en el mismo conjunto
    # de 3^23 residuos. Para el índice del representante en la
    # columna se excluyen primero los vecinos de 16, luego la
    # parte de cada entrada de 39 que quedaba libre.
    r = R["O"]["B"]["PRIMERO"][i]
    libres = P[23]-sum(P[23-h] for h, _ in mask)
    for h, v, _, _, solapa in R["preparadas"](r):
        if solapa:
            continue
        f = R["toca"](mask, h, r//9+(v << 16))
        assert f in (0, 1)
        libres -= (1-int(f))*P[23-h]
    assert 0 < libres <= P[23]
    return libres


def cuenta(r):
    anterior = R["cuenta"](r)[-1]
    l = quedan(r % 9, R["seleccion"](R["tipo"](r)))
    n = CUENTA[G[r][1]]
    extra = Q(l*n, TOTAL*P[23])
    comun = Q((P[23]-l)*n, TOTAL*P[23])
    return anterior, Q(n, TOTAL), comun, extra, anterior+extra


def main():
    if not __debug__:
        raise SystemExit("Se requieren comprobaciones activas")
    tabla = {r: cuenta(r) for r in G}
    medias = tuple(sum(v)/len(tabla) for v in zip(*tabla.values()))
    print("Conteos por palabras de paridad")
    for p, fila in SALIDAS.items():
        print(p, *fila, CUENTA[p])
    print("Fracciones de 39 o 16, cruce, común, adicional y unión")
    print(*medias, sep="\n")
    A = runpy.run_path(str(C/"CodexBSeisTablas.py"))
    assert SALIDAS == A["FILAS"] and A["G"] == G
    assert all(tabla[r] == A["cuenta"](r) for r in tabla)
    print("Coinciden las cinco fracciones en los", len(tabla), "padres")


if __name__ == "__main__":
    main()
