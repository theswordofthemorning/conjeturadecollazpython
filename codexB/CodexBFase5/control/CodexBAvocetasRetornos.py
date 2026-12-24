"""Codex B. Control entero de los primeros regresos de R1696–1718."""

import argparse
import csv
from fractions import Fraction
from pathlib import Path


def exige(condicion, *datos):
    if not condicion:
        raise ValueError(datos)


def ajusta(ancho):
    """Busca los dos plazos. Solo compara productos enteros."""
    exige(1 < ancho <= 3, ancho)
    a, r, b, s = 1, 0, 1, 1
    n, d = ancho.as_integer_ratio()
    while True:
        u, v = 2**a, 3**r
        x, y = 3**s, 2**b
        exige(a * s - b * r == 1 and u > v and x > y, a, r, b, s)
        exige(n * v * y <= d * u * x, ancho, a, b)
        if max(d * u * y, d * x * v) < n * y * v:
            return a, r, b, s, n * v * y == d * u * x
        if u * y > v * x:
            a, r = a + b, r + s
        else:
            b, s = b + a, s + r


def fases(hasta):
    """Produce (i, 2^i, 3^m, m) para m = mínimo exponente que cubre 2^i."""
    cubo = 1
    m = 0
    for i in range(hasta + 1):
        dos = 1 << i
        if dos > cubo:
            cubo *= 3
            m += 1
        exige(cubo < 3 * dos <= 3 * cubo, i, m)
        yield i, dos, cubo, m


def busca_directa(ancho, a, b):
    """Primeros desplazamientos en las dos direcciones, sin usar el algoritmo de fracciones."""
    n, d = ancho.as_integer_ratio()
    sube = baja = None
    for j, dos, tres, m in fases(max(a, b)):
        if j:
            if sube is None and 3 * dos * d < n * tres:
                sube = (j, m - 1)
            if baja is None and tres * d < n * dos:
                baja = (j, m)
    exige(sube is not None and baja is not None, ancho, a, b)
    return (*sube, *baja)


def controla(nombre, alfa, beta, hasta, pesos):
    exige(Fraction(1, 3) <= alfa < beta <= 1, alfa, beta)
    a, r, b, s, junta = ajusta(beta / alfa)
    otro = busca_directa(beta / alfa, a, b)
    exige(otro == (a, r, b, s), nombre, otro)
    techo = max(a, b) if junta else a + b
    an, ad = alfa.as_integer_ratio()
    bn, bd = beta.as_integer_ratio()
    alto, bajo = bn * 3**r, bd * 2**a
    uno, dos = an * 3**s, ad * 2**b
    tramos = [0, 0, 0]
    primero = anterior = proximo = inicio = None
    mayor = 0
    for i, p, q, m in fases(hasta):
        dentro = an * q < p * ad and p * bd <= bn * q
        if nombre == "octavo":
            doble = pesos[i + 1] == m and pesos[i + 3] == pesos[i + 2]
            exige(dentro == doble and 8 * p != 3 * q, nombre, i)
        if nombre == "pareja44" and i >= 10:
            exige(dentro == (pesos[i + 7] - m == 5), nombre, i)
        if not dentro:
            continue
        if primero is None:
            primero = i
        else:
            hueco = i - anterior
            exige(proximo == i, nombre, anterior, i, proximo)
            tramos[banda] += 1
            if hueco > mayor:
                mayor = hueco
                inicio = anterior
        anterior = i
        banda = 0 if p * bajo <= q * alto else 1 if uno * q < dos * p else 2
        proximo = i + (a, b, a + b)[banda]
    if primero is None:
        exige(hasta + 1 < techo, nombre, hasta, techo)
    else:
        exige(primero < techo and hasta < proximo <= anterior + techo, nombre, proximo)
    exige(mayor <= techo and (not junta or not tramos[2]), nombre, tramos)
    return dict(caso=nombre, alfa=alfa, beta=beta, a=a, r=r, b=b, s=s,
                cortes_juntos=int(junta), plazo=techo, hasta=hasta, primera=primero,
                visitas=sum(tramos) + int(primero is not None), veces_izq=tramos[0],
                veces_der=tramos[1], veces_centro=tramos[2], maximo_visto=mayor,
                desde=inicio, ultima=anterior)


def casos(valores):
    tercio = Fraction(1, 3)
    yield "todas", tercio, Fraction(1)
    yield "peso", Fraction(1, 2), Fraction(1)
    yield "pares", Fraction(1, 2), Fraction(2, 3)
    yield "junto", Fraction(2, 3), Fraction(1)
    yield "octavo", tercio, Fraction(3, 8)
    yield "pareja44", Fraction(81, 128), Fraction(1)
    for n in valores:
        yield f"umbral{n}", tercio, Fraction(n + 1, 3 * n)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--hasta", type=int, required=True, help="último índice incluido")
    p.add_argument("--denominadores", nargs="+", type=int, required=True)
    p.add_argument("--salida", type=Path, required=True, help="CSV nuevo")
    op = p.parse_args()
    if op.hasta < 0 or min(op.denominadores) <= 0:
        p.error("índice no negativo y denominadores positivos")
    pesos = [m for _, _, _, m in fases(op.hasta + 7)]
    filas = [controla(*caso, op.hasta, pesos) for caso in casos(op.denominadores)]
    with op.salida.open("x", encoding="utf8", newline="") as f:
        salida = csv.DictWriter(f, fieldnames=filas[0].keys(), lineterminator="\n")
        salida.writeheader()
        salida.writerows(filas)


if __name__ == "__main__":
    main()
