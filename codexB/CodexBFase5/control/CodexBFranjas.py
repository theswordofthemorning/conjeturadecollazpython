"""Cruza las V, los mínimos por componente y los caminos de J en techos finitos.
Usa enteros y fracciones exactas. Las cuentas son verificaciones de ejemplos.
"""

import csv
from fractions import Fraction
from pathlib import Path
import runpy
import sys

CARPETA = Path(__file__).resolve().parent
ABIERTA = runpy.run_path(str(CARPETA / "CodexBTechos.py"))["por_componentes"]
PRECIO = runpy.run_path(str(CARPETA / "CodexBPrecio.py"))["minimo"]


def T(x):
    return x // 2 if x % 2 == 0 else (3*x+1) // 2


def pie(P):
    x = P
    while x % 3 == 2:
        x = (2*x-1) // 3
    return x


def reales(b):
    """Al recorrer x en orden, se conserva para cada vértice la altura
    mínima que ha costado llegar desde cualquier entero anterior.
    """
    coste = [b+1] * (b+1)
    bajas = {}
    for x in range(1, b+1):
        z, h, mejor = x, 0, b+1
        camino = {}
        while z <= b and z not in camino:
            h = max(h, z)
            camino[z] = h
            mejor = min(mejor, max(coste[z], h))
            if h >= mejor:
                # Seguir puede mejorar el coste futuro para otro x.
                # Sólo se corta si un camino anterior domina el resto.
                if coste[z] <= h:
                    break
            z = T(z)
        for z, h in camino.items():
            coste[z] = min(coste[z], h)
        if x % 6 in (1, 3):
            if mejor <= b:
                assert x < mejor and mejor % 6 == 2 and mejor not in bajas
                bajas[mejor] = x
        else:
            assert mejor == x
    return bajas


def componentes(b):
    """Oráculo independiente. Sigue las flechas dirigidas y distingue
    salida (clave positiva) y ciclo (negativo de su máximo).
    """
    claves = [0] * (b+1)
    raices = {}
    for x in range(1, b+1):
        z = x
        tramo = {}
        while z <= b and not claves[z] and z not in tramo:
            tramo[z] = len(tramo)
            z = T(z)
        if z > b:
            clase = z
        elif claves[z]:
            clase = claves[z]
        else:
            clase = -max(list(tramo)[tramo[z]:])
        for y in tramo:
            claves[y] = clase
        raices.setdefault(clase, x)
    return claves, raices


def control(b, bajas, por_altura, ciclos):
    claves, raices = componentes(b)
    assert {p for p in ciclos if p <= b} == {-y for y in raices if y < 0}
    assert len(raices) == (b+5)//6+(b+3)//6-(b+4)//6+sum(y < 0 for y in raices)
    vertices = {x for x in range(1, b+1, 2) if x % 3 != 2}
    J = {pie(h): bajas.get(h, 0) for h in range(2, b+1, 6)}
    assert len(J) == (b+4)//6 and J.keys() <= vertices
    assert vertices - set(J.values()) == set(raices.values())
    assert set(raices.values()) == (vertices - {y for p, y in por_altura.items() if p <= b}
                                     | {raices[c] for c in raices if c < 0})
    assert all(not y or claves[x] == claves[y] for x, y in J.items())
    sin_ver = vertices.copy()
    largos = {}
    for clave, a in raices.items():
        x, n = a, 0
        while x:
            sin_ver.remove(x)
            assert a <= x and claves[x] == clave
            n += 1
            if x not in J:
                assert clave > b
                break
            if not J[x]:
                assert clave < 0 and x == pie(-clave)
            x = J[x]
        largos[a] = n
    circ = 0
    while sin_ver:
        a = sin_ver.pop()
        x = J[a]
        while x != a:
            sin_ver.remove(x)
            x = J[x]
        circ += 1
    return claves, raices, largos, circ


def test(N):
    for x in range(1, N):
        z, d = x, 0
        while d < N and 1 < z < N:
            z = T(z)
            d += 1
        if z != 1:
            return x, z, d
    raise AssertionError("Falta el segundo mínimo")


def principal():
    if not __debug__:
        raise ValueError("Las comprobaciones deben estar habilitadas")
    K = 16
    tope = 2**K-1
    gastos, _, ciclos = ABIERTA(tope)
    retiro = {p: x for x, p in gastos.items()}
    bajas = reales(tope)
    assert set(bajas) == set(retiro) - ciclos
    # Comprobación en este intervalo, sin usarla como lema general.
    assert ciclos == {2} and all(retiro[h] == x for h, x in bajas.items())
    for b in range(1, 193):
        control(b, bajas, retiro, ciclos)
    tabla = csv.writer(sys.stdout, lineterminator="\n")
    tabla.writerow(["k", "N", "M", "primera_salida_P", "fecha_T", "V_clasica",
                    "precio_en_P", "abiertas", "cerradas_con_ciclo_T", "vueltas_J",
                    "longitud_camino_M"])
    for k in range(2, K+1):
        N = 2**k
        claves, r, largos, v = control(N-1, bajas, retiro, ciclos)
        m, P, d = test(N)
        assert m == sorted(r.values())[1] == min(y for y in largos if y > 1)
        assert P == claves[m] and N <= P < 2*N and P % 3 == 2
        assert 2*P % 6 == 4 and T((2*P-1)//3) == P
        assert componentes(P-1)[1][P] == m
        (_, u, _), _ = PRECIO(P, (Fraction(1), P))
        tabla.writerow([k, N, m, P, d, 2*P, u, sum(y > 0 for y in r),
                        sum(y < 0 for y in r), v, largos[m]])


if __name__ == "__main__":
    principal()

