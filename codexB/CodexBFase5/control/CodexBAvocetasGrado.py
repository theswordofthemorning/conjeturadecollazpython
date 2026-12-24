"""Avocetas R1719–1728. Conteo entero por perfiles y por orígenes."""

import argparse
import csv
import importlib.util
import math
from collections import Counter
from fractions import Fraction
from pathlib import Path


def exige(v, *datos):
    if not v:
        raise ValueError(datos)


def carga():
    ruta = Path(__file__).with_name("CodexBAvocetasRetornos.py")
    spec = importlib.util.spec_from_file_location("retornos", ruta)
    f = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(f)
    return f


def parametros(f, ancho):
    s = math.ceil(9 * ancho) - 1
    beta = (1 + min(Fraction(1, 2), (9 * ancho - s) / (s + 1))) / 3
    exige(3 * beta > 1 and 2 * beta <= 1 and s * beta < 3 * ancho, s, beta, ancho)
    a, _, b, _, junta = f.ajusta(3 * beta)
    return s, beta, max(a, b) if junta else a + b


def literal(h, maximo, potencias):
    """Recorre directamente n < 2^h y calcula el coste desde T^h."""
    cuenta = Counter()
    for n in range(1 << h):
        y = n
        w = 0
        for i in range(h):
            if potencias[w] < (1 << i):
                break
            if y % 2:
                w += 1
                y = (3 * y + 1) // 2
            else:
                y //= 2
        else:
            coste = (y << h) * potencias[h - w] - n * potencias[h]
            cuenta[maximo - coste] += 1
    exige(min(cuenta) == 0 and cuenta[0] == 1, h, cuenta[0])
    return cuenta


def perfiles(h, minimos, potencias, maximo, limite):
    """Descarta un prefijo sólo si la pérdida ya cargada excede el límite."""
    cuenta = Counter()
    pila = [(0, 0, 0, 0)]
    while pila:
        i, w, coste, cargo = pila.pop()
        for paso in (0, 1):
            v = w + paso
            z = coste + (paso * potencias[h - v] << i)
            if i + 1 == h:
                perdida = maximo - z
                exige(0 <= cargo <= 12 * perdida, i, h, cargo, perdida)
                if perdida <= limite:
                    cuenta[perdida] += 1
                continue
            m = minimos[i + 1]
            if v < m:
                continue
            dif = (potencias[h - m] - potencias[h - v]) << (i + 1)
            nuevo = cargo + (1 if i + 2 == h else 3) * dif
            if nuevo <= 12 * limite:
                pila.append((i + 1, v, z, nuevo))
    return cuenta


def maximo_entero(h, m, p):
    return sum(p[h - m[j] - 1] << j for j in range(h) if j == h - 1 or m[j] < m[j+1])


def cota(pausas, k):
    return 4 * sum(math.comb(pausas, j) * math.comb(k - j, j)
                   for j in range(k // 2 + 1))


def lectura(f, h, comprobar, anchos):
    d = h - 2
    m = [v for _, _, _, v in f.fases(h)]
    p = [3**i for i in range(h + 1)]
    tope = maximo_entero(h, m, p)
    limite = math.floor(max(anchos) * p[h])
    tabla = perfiles(h, m, p, tope, limite)
    if comprobar:
        todas = literal(h, tope, p)
        exige(tabla == {k: v for k, v in todas.items() if k <= limite}, h, "literal")
    for ancho, (s, beta, plazo) in anchos.items():
        a, b = beta.as_integer_ratio()
        sitios = [i for i in range(d) if (b << i) <= a * p[m[i]]]
        exige(all(m[i] == m[i+1] for i in sitios), h, ancho, sitios)
        pago = ancho * p[h]
        abierta = sum(t for k, t in tabla.items() if k < pago)
        igual = tabla[pago]
        cerrada = abierta + igual
        bajo = math.comb(d // plazo, s)
        directa = math.comb(len(sitios), s)
        alto = cota(d - m[d], 2 * s + 1)
        exige(d // plazo <= len(sitios), h, ancho, "sitios")
        exige(bajo <= directa <= abierta <= cerrada <= alto, h, ancho, "recuento")
        if d >= 2 * s * plazo:
            exige((d+1)**s <= (2*plazo)**s * math.factorial(s) * abierta, h, ancho)
        exige(alto <= 4 * (s+1) * 2**(2*s+1) * (d+1)**s, h, ancho)
        if ancho == Fraction(1, 8):
            exige(abierta == 2*h + 4 + int(m[d+1] == m[d]) -
                  sum(v for j, _, _, v in f.fases(h+2) if h <= j), h, ancho)
        yield dict(largo=h, ancho=ancho, grado=s, beta=beta, plazo=plazo, lugares=len(sitios),
                   inferior=bajo, por_sitios=directa, abierta=abierta, igualdad=igual,
                   cerrada=cerrada, superior=alto, literal=int(comprobar))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--literal", type=int, required=True, help="todos los largos desde dos")
    p.add_argument("--largos", type=int, nargs="+", required=True, help="largos adicionales")
    p.add_argument("--anchos", type=Fraction, nargs="+", required=True)
    p.add_argument("--salida", type=Path, required=True)
    op = p.parse_args()
    if op.literal < 1 or min(op.largos) < 2 or min(op.anchos) <= 0:
        p.error("revisar largos y anchos")
    f = carga()
    anchos = {v: parametros(f, v) for v in op.anchos}
    largos = sorted(set(range(2, op.literal + 1)) | set(op.largos))
    with op.salida.open("x", encoding="utf8", newline="") as archivo:
        salida = None
        for h in largos:
            for fila in lectura(f, h, h <= op.literal, anchos):
                if salida is None:
                    salida = csv.DictWriter(archivo, fieldnames=fila, lineterminator="\n")
                    salida.writeheader()
                salida.writerow(fila)


if __name__ == "__main__":
    main()
