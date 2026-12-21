"""Contraste por series racionales y un vector positivo en cada fila."""
import argparse
import csv
from fractions import Fraction
from pathlib import Path
import re


def logaritmo(x, n):
    """Cotas usando la serie de 2*atanh((x-1)/(x+1)) para x >= 1."""
    z = (x - 1) / (x + 1)
    assert 0 <= z < 1
    v = 2 * sum(z**(2 * k + 1) / (2 * k + 1) for k in range(n))
    return v, v + 2 * z**(2 * n + 1) / ((2 * n + 1) * (1 - z**2))


def expone(z, n, arriba):
    """Tras n términos, la cola se acota por progresión geométrica."""
    assert 0 <= z < n + 1
    d = Fraction(1)
    suma = Fraction()
    for i in range(n):
        suma += d
        d = d * z / (i + 1)
    if arriba:
        suma += d / (1 - z / (n + 1))
    escala = 10**25
    return Fraction((suma * escala // 1) + arriba, escala)


def verificar(tabla, lean, n):
    l2, u2 = logaritmo(Fraction(2), n)
    l3, u3 = logaritmo(Fraction(3), n)
    assert 6309 * u3 < 10000 * l2
    l17, _ = logaritmo(Fraction(17, 10), n)
    _, u27 = logaritmo(Fraction(27, 20), n)
    assert 6309 * l17 / 10000 > u27 + u2 / 20
    d = Fraction(201, 100000)
    gasto = Fraction()
    redondeado = 0
    esperado = anterior = 0
    datos = dict()
    for fila in lean.read_text(encoding="utf-8").splitlines():
        hallado = re.fullmatch(r"\s*\| (\d+) => \((\d+),(\d+),(\d+)\)", fila)
        if hallado:
            i, t, c, r = map(int, hallado.groups())
            assert i not in datos
            datos[i] = (t, c, r)
    assert set(datos) == set(range(20)) and datos[0] == (0, 0, 0)
    with tabla.open(encoding="utf-8") as archivo:
        filas = [tuple(map(int, f)) for f in list(csv.reader(archivo))[1:]]
    assert [f[0] for f in filas] == [*range(1, 20), 0]
    for i, tiempo, inicio, fin, margen, saldo in filas:
        t = Fraction(tiempo, 100)
        c = Fraction(inicio, 10000)
        s = Fraction(fin, 10000)
        assert t > 0 and 0 < (s - c) * t <= Fraction(1, 20)
        a = expone(l2 * t, n, False)
        b = expone(u2 * t * s, n, True)
        h = expone(l3 * t * c, n, False)
        # Vector (1,z) elegido entre las dos restricciones de fila.
        assert 2 * h > b
        z = (b / (2 * h - b) + 2 / b - 1 / a) / 2
        assert z > 0 and b / a + b * z < 2 and b * (1 + z) / h < 2 * z
        assert (2 * a - b) * (2 * h - b) - a * b**2 >= Fraction(margen, 10**9) > 0
        if i:
            esperado += 1
            assert i == esperado and inicio == anterior
            anterior = fin
            gasto += d / t
            redondeado += (201000 + tiempo - 1) // tiempo
            assert datos[i] == (tiempo, fin, redondeado)
            neto = s - 1 - gasto
            if i <= 16:
                assert gasto >= d and neto <= -d
            if i == 19:
                assert s - 1 - Fraction(redondeado, 10**6) > Fraction(87, 10000)
        else:
            assert (tiempo, inicio, fin) == (33, 10000, 10260)
            neto = (s - c) / 2 - d / t
            assert neto > Fraction(69, 10000)
        assert saldo == neto * 10**9 // 1
    print("Confirmadas las 19 filas, la auxiliar, los dos sesgos y las cotas de Lean")


if __name__ == "__main__":
    argumentos = argparse.ArgumentParser(description=__doc__)
    argumentos.add_argument("--tabla", type=Path, required=True)
    argumentos.add_argument("--lean", type=Path, required=True)
    argumentos.add_argument("--terminos", type=int, required=True)
    opciones = argumentos.parse_args()
    verificar(opciones.tabla, opciones.lean, opciones.terminos)
