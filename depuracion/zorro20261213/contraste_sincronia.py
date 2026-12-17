"""Todos los terminales, lado por lado, en las componentes con relojes en conflicto."""
import argparse
from collections import Counter
from itertools import combinations
from pathlib import Path

from control_persistencia import elegido, valor
from control_regreso_total import exigir, hojas


def trayectoria(a, H):
    primera = {}
    visitas = {}
    for i in range(1025):
        visitas.setdefault(a, i)
        for s in hojas(a):
            primera.setdefault(s, i)
        if a == 1 and i >= H:
            return primera, visitas
        a = (a+(2*a+1)*(a % 2))//2
    raise ArithmeticError(a)


def resolver(fila):
    altura, raiz, indice, coste, tipos, *filas = fila.split()
    h, s, n = map(int, (altura, raiz, indice))
    H = 6*h//5
    origen = 18*n+13
    objetivos, _ = trayectoria(origen, 0)
    primeras = {}
    inicial = set()
    fechas = {}
    for linea in filas:
        v, i, j, k = map(int, linea.split(","))
        exigir(v not in fechas and H < i < j <= k, linea)
        huella, valores = trayectoria(valor(v), H)
        exigir(valores[27*n+20] == k, linea)
        inicial.update(t for t, r in huella.items() if r <= H)
        primeras[v] = huella
        fechas[v] = (i, j, k)
    exigir(s in inicial and inicial.isdisjoint(objetivos), s)
    exigir(set(tipos) == {str(min(l, 2)) for l in objetivos.values()}, fila)
    for v, huella in primeras.items():
        i, j, k = fechas[v]
        esperado = {t: i if l == 0 else j if l == 1 else k+l-1 for t, l in objetivos.items()}
        real = {t: r for t, r in huella.items() if t not in inicial}
        exigir(real == esperado, (s, v))
        primeras[v] = real
    mejores = {t: min(huella[t] for huella in primeras.values()) for t in objetivos}
    def basta(lados):
        return all(any(primeras[v][t] == i for v in lados) for t, i in mejores.items())
    cantidad, testigo = next((m, grupo) for m in range(1, 4)
                             for grupo in combinations(primeras, m) if basta(grupo))
    exigir(cantidad == int(coste), (s, cantidad))
    w = min((v for v in fechas if elegido(v)), default=-1)
    voto = (2 << h) <= w < (4 << h)
    return h, s, len(fechas), len(inicial), len(objetivos), cantidad, int(voto), *testigo


if __name__ == "__main__":
    analizador = argparse.ArgumentParser()
    analizador.add_argument("ejemplos", type=Path)
    args = analizador.parse_args()
    cuenta = Counter()
    for fila in args.ejemplos.read_text(encoding="ascii").splitlines():
        datos = resolver(fila)
        print(*datos)
        cuenta[datos[5], datos[6]] += 1
    print("total", sorted(cuenta.items()))
